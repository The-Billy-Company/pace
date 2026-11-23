#!/usr/bin/env python3
# Copyright (c) 2026 The Billy Company.
"""Reproduce the Sunstone pilot from pinned Charon LLBC, rejecting unsupported operations."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import Dict, List, Union

Json = Union[None, bool, int, str, List['Json'], Dict[str, 'Json']]
ROOT = Path(__file__).resolve().parent.parent
PILOT = ROOT / 'Pilots' / 'Sunstone'
SOURCE = PILOT / 'Source'
ARTIFACTS = PILOT / 'Artifacts'
LLBC = ARTIFACTS / 'sunstone_cost_pilot.llbc'
LEAN = ROOT / 'Pace' / 'Pilots' / 'Sunstone'
PROGRAM = LEAN / 'Program.lean'
PINS = ARTIFACTS / 'pins.json'
MANIFEST = ARTIFACTS / 'manifest.json'
SUBJECT = 'sunstone_cost_pilot::charref::accumulate'
U32_MAX = 2**32 - 1


class FrontendError(ValueError):
    """An input is outside the explicitly supported LLBC fragment."""


def table(value: Json, context: str) -> dict[str, Json]:
    if not isinstance(value, dict):
        raise FrontendError(f'{context}: expected object')
    return value


def array(value: Json, context: str) -> list[Json]:
    if not isinstance(value, list):
        raise FrontendError(f'{context}: expected array')
    return value


def natural(value: Json, context: str) -> int:
    if type(value) is not int or value < 0:
        raise FrontendError(f'{context}: expected natural number')
    return value


def tagged(value: Json, context: str) -> tuple[str, Json]:
    obj = table(value, context)
    if len(obj) != 1:
        raise FrontendError(f'{context}: expected one enum constructor')
    return next(iter(obj.items()))


def require(condition: bool, message: str) -> None:
    if not condition:
        raise FrontendError(message)


def empty_generics(value: Json) -> None:
    obj = table(value, 'generics')
    require(set(obj) == {'regions', 'types', 'const_generics', 'trait_refs'}, 'unexpected generics fields')
    require(all(item == [] for item in obj.values()), 'generic operations are unsupported')


@dataclass(frozen=True)
class Node:
    kind: str
    args: tuple['Node | int', ...]

    def lean(self) -> str:
        parts = [arg.lean() if isinstance(arg, Node) else str(arg) for arg in self.args]
        return '(' + '.' + self.kind + (' ' + ' '.join(parts) if parts else '') + ')'

    def shift(self) -> Node:
        if self.kind == 'var':
            return Node('var', (int(self.args[0]) + 1,))
        return Node(self.kind, tuple(arg.shift() if isinstance(arg, Node) else arg for arg in self.args))


def expression(value: Node) -> Node:
    require(value.kind in {'lit', 'var', 'add', 'mul'}, 'expected an integer expression')
    return value


def test(value: Node) -> Node:
    require(value.kind in {'ge', 'gt'}, 'expected a comparison')
    return value


class Frontend:
    def __init__(self, document: Json):
        root = table(document, 'LLBC')
        require(root.get('charon_version') == '0.1.322', 'unrecognized Charon schema/version')
        require(root.get('has_errors') is False, 'Charon reported translation errors')
        self.crate = table(root.get('translated'), 'translated crate')
        require(self.crate.get('crate_name') == 'sunstone_cost_pilot', 'wrong crate')
        require(self.crate.get('preset') == 'Aeneas', 'wrong Charon preset')
        self.functions = self.declarations('fun_decls')
        self.globals = self.declarations('global_decls')
        self.constants: dict[int, Json] = {}
        self.scalar_types: dict[int, Json] = {}
        self.index_interned(document)
        self.active_constants: set[int] = set()

    def declarations(self, key: str) -> dict[int, dict[str, Json]]:
        result: dict[int, dict[str, Json]] = {}
        for item in array(self.crate.get(key), key):
            if item is None:
                continue
            declaration = table(item, key)
            identifier = natural(declaration.get('def_id'), 'declaration id')
            require(identifier not in result, 'duplicate declaration id')
            result[identifier] = declaration
        return result

    def index_interned(self, value: Json) -> None:
        if isinstance(value, dict):
            if set(value) == {'Value'}:
                pair = value['Value']
                if isinstance(pair, list) and len(pair) == 2 and type(pair[0]) is int:
                    payload = pair[1]
                    if isinstance(payload, list) and len(payload) == 2 and isinstance(payload[0], dict):
                        if set(payload[0]) & {'Integer', 'Bool', 'Call'}:
                            old = self.constants.setdefault(pair[0], payload)
                            require(old == payload, 'conflicting interned constant')
                    if isinstance(payload, dict) and set(payload) == {'Scalar'}:
                        old = self.scalar_types.setdefault(pair[0], payload)
                        require(old == payload, 'conflicting interned scalar type')
            for nested in value.values():
                self.index_interned(nested)
        elif isinstance(value, list):
            for nested in value:
                self.index_interned(nested)

    @staticmethod
    def name(declaration: dict[str, Json]) -> str:
        meta = table(declaration.get('item_meta'), 'item metadata')
        segments = []
        for segment in array(meta.get('name'), 'item name'):
            tag, data = tagged(segment, 'name segment')
            if tag != 'Ident':
                return ''
            ident = array(data, 'identifier')
            require(len(ident) == 2 and isinstance(ident[0], str) and ident[1] == 0, 'ambiguous identifier')
            segments.append(str(ident[0]))
        return '::'.join(segments)

    def scalar_type(self, value: Json) -> str:
        tag, data = tagged(value, 'interned type')
        if tag == 'Value':
            pair = array(data, 'interned type value')
            require(len(pair) == 2, 'bad interned type')
            inner = pair[1]
        else:
            require(tag == 'Deduplicated', 'unsupported type encoding')
            identifier = natural(data, 'type reference')
            require(identifier in self.scalar_types, 'unresolved scalar type')
            inner = self.scalar_types[identifier]
        obj = table(inner, 'scalar type')
        if obj == {'Scalar': 'Bool'}:
            return 'Bool'
        require(obj == {'Scalar': {'Integer': {'Unsigned': 'U32'}}}, 'only u32 and bool locals are supported')
        return 'U32'

    def body(self, declaration: dict[str, Json]) -> dict[str, Json]:
        meta = table(declaration.get('item_meta'), 'item metadata')
        require(meta.get('is_local') is True and meta.get('is_extern') is False, 'foreign definition')
        require(meta.get('opacity') == 'Transparent' and meta.get('has_errors') is False, 'opaque or erroneous definition')
        if declaration.get('src') != 'Normal':
            src_tag, src_data = tagged(declaration.get('src'), 'definition source')
            require(src_tag == 'GlobalInitializer', 'unsupported definition source')
            initializer = table(src_data, 'global initializer')
            require(initializer.get('id') in self.active_constants, 'unbound constant initializer')
            empty_generics(initializer.get('generics'))
        generics = table(declaration.get('generics'), 'declaration generics')
        require(all(value == [] for value in generics.values()), 'generic declaration')
        tag, value = tagged(declaration.get('body'), 'function body')
        require(tag == 'Structured', 'only structured LLBC is supported')
        body = table(value, 'structured body')
        require(body.get('bound_body_regions') == 0, 'bound regions are unsupported')
        locals_ = table(body.get('locals'), 'locals')
        for index, local in enumerate(array(locals_.get('locals'), 'locals array')):
            record = table(local, 'local')
            require(record.get('index') == index, 'non-sequential local ids')
            self.scalar_type(record.get('ty'))
        return body

    @staticmethod
    def statements(block: Json) -> list[dict[str, Json]]:
        return [table(item, 'statement') for item in array(table(block, 'block').get('statements'), 'statements')]

    @staticmethod
    def local(place: Json) -> int:
        obj = table(place, 'place')
        tag, value = tagged(obj.get('kind'), 'place kind')
        require(tag == 'Local', 'projected and foreign places are unsupported here')
        return natural(value, 'local id')

    def constant_payload(self, value: Json) -> list[Json]:
        tag, data = tagged(value, 'interned constant')
        if tag == 'Value':
            pair = array(data, 'constant value')
            require(len(pair) == 2, 'bad interned constant')
            return array(pair[1], 'typed constant')
        require(tag == 'Deduplicated', 'unsupported constant encoding')
        identifier = natural(data, 'constant reference')
        require(identifier in self.constants, 'unresolved constant reference')
        return array(self.constants[identifier], 'constant payload')

    def literal(self, value: Json) -> int | bool:
        payload = self.constant_payload(value)
        require(len(payload) == 2, 'bad typed constant')
        tag, data = tagged(payload[0], 'constant expression')
        if tag == 'Bool':
            require(type(data) is bool, 'bad boolean constant')
            require(self.scalar_type(payload[1]) == 'Bool', 'boolean constant type mismatch')
            return bool(data)
        if tag == 'Integer':
            integer = table(data, 'integer literal')
            unsigned = array(integer.get('Unsigned'), 'unsigned literal')
            require(len(unsigned) == 2 and unsigned[0] == 'U32' and isinstance(unsigned[1], str), 'only u32 literals are supported')
            require(self.scalar_type(payload[1]) == 'U32', 'integer constant type mismatch')
            value_ = int(str(unsigned[1]))
            require(0 <= value_ <= U32_MAX, 'out-of-range u32 constant')
            return value_
        require(tag == 'Call', 'unsupported constant expression')
        call = array(data, 'constant initializer')
        require(len(call) == 2 and call[1] == [], 'constant call with arguments')
        pointer = table(call[0], 'initializer pointer')
        empty_generics(pointer.get('generics'))
        kind, identifier = tagged(pointer.get('kind'), 'initializer pointer kind')
        require(kind == 'Fun', 'unsupported constant initializer pointer')
        fun_id = natural(identifier, 'initializer id')
        require(fun_id in self.functions, 'missing constant initializer')
        return self.evaluate_constant(self.functions[fun_id])

    def global_value(self, value: Json) -> int:
        obj = table(value, 'global reference')
        empty_generics(obj.get('generics'))
        identifier = natural(obj.get('id'), 'global id')
        require(identifier in self.globals and identifier not in self.active_constants, 'missing or recursive global')
        declaration = self.globals[identifier]
        require(declaration.get('global_kind') == 'NamedConst', 'only immutable named constants are supported')
        meta = table(declaration.get('item_meta'), 'global metadata')
        require(meta.get('is_local') is True and meta.get('opacity') == 'Transparent', 'foreign or opaque constant')
        self.active_constants.add(identifier)
        try:
            result = self.literal(declaration.get('value'))
        finally:
            self.active_constants.remove(identifier)
        require(type(result) is int, 'expected an integer global')
        return int(result)

    def operand(self, value: Json, env: dict[int, Node]) -> Node:
        tag, data = tagged(value, 'operand')
        if tag in {'Move', 'Copy'}:
            place = array(data, 'copy operand')[0] if tag == 'Copy' else data
            identifier = self.local(place)
            require(identifier in env, 'uninitialized or dead local')
            return env[identifier]
        if tag == 'Read':
            place = table(data, 'read place')
            place_tag, reference = tagged(place.get('kind'), 'read kind')
            require(place_tag == 'Global', 'only constant global reads are supported')
            return Node('lit', (self.global_value(reference),))
        require(tag == 'Const', 'unsupported operand')
        literal = self.literal(data)
        require(type(literal) is int, 'boolean literal used as integer operand')
        return Node('lit', (int(literal),))

    def assigned(self, value: Json, env: dict[int, Node]) -> tuple[Node, bool]:
        tag, data = tagged(value, 'rvalue')
        if tag == 'Use':
            values = array(data, 'use rvalue')
            require(len(values) == 2 and values[1] == 'Yes', 'unsupported use semantics')
            return self.operand(values[0], env), False
        require(tag == 'BinaryOp', 'unsupported rvalue')
        values = array(data, 'binary operation')
        require(len(values) == 3, 'bad binary operation')
        operator = values[0]
        left, right = expression(self.operand(values[1], env)), expression(self.operand(values[2], env))
        if operator in ('Ge', 'Gt'):
            return Node(str(operator).lower(), (left, right)), False
        require(operator in ({'Mul': 'Panic'}, {'Add': 'Panic'}), 'unsupported arithmetic or overflow semantics')
        return Node('mul' if operator == {'Mul': 'Panic'} else 'add', (left, right)), True

    def switch(self, value: Json, env: dict[int, Node]) -> tuple[Node, list[dict[str, Json]], list[dict[str, Json]]]:
        switch = table(value, 'switch')
        require(set(switch) == {'data', 'branches'}, 'unsupported switch fields')
        data = table(switch.get('data'), 'switch data')
        require(set(data) == {'scrutinee', 'branches', 'fallback'}, 'unsupported switch data')
        tag, operand = tagged(data.get('scrutinee'), 'switch scrutinee')
        require(tag == 'Value', 'unsupported switch scrutinee')
        condition = test(self.operand(operand, env))
        branches = array(switch.get('branches'), 'switch branches')
        require(len(branches) == 2, 'only boolean two-arm switches are supported')
        mapping = array(data.get('branches'), 'switch mapping')
        require(len(mapping) == 1, 'only one explicit boolean case is supported')
        case = array(mapping[0], 'boolean case')
        require(len(case) == 2 and self.literal(case[0]) is False and case[1] == 1 and data.get('fallback') == 0, 'unexpected boolean switch mapping')
        return condition, self.statements(branches[0]), self.statements(branches[1])

    def validate_operand(self, value: Json) -> None:
        tag, data = tagged(value, 'operand')
        if tag == 'Copy':
            values = array(data, 'copy operand')
            require(len(values) == 2, 'bad copy operand')
            self.local(values[0])
        elif tag == 'Move':
            self.local(data)
        elif tag == 'Read':
            place = table(data, 'read place')
            place_tag, reference = tagged(place.get('kind'), 'read kind')
            require(place_tag == 'Global', 'unsupported read place')
            self.global_value(reference)
        elif tag == 'Const':
            require(type(self.literal(data)) is int, 'unsupported operand literal')
        else:
            raise FrontendError(f'unsupported operand: {tag}')

    def validate_rvalue(self, value: Json) -> None:
        tag, data = tagged(value, 'rvalue')
        values = array(data, 'rvalue fields')
        if tag == 'Use':
            require(len(values) == 2 and values[1] == 'Yes', 'unsupported use semantics')
            self.validate_operand(values[0])
        else:
            require(tag == 'BinaryOp' and len(values) == 3, 'unsupported rvalue')
            require(values[0] in ('Ge', 'Gt', {'Mul': 'Panic'}, {'Add': 'Panic'}),
                    'unsupported arithmetic or overflow semantics')
            self.validate_operand(values[1])
            self.validate_operand(values[2])

    def validate_block(self, statements: list[dict[str, Json]]) -> None:
        for statement in statements:
            value = statement.get('kind')
            if value == 'Return':
                continue
            tag, data = tagged(value, 'statement kind')
            if tag in {'StorageLive', 'StorageDead'}:
                natural(data, 'storage local')
            elif tag == 'Borrowck':
                kind, place = tagged(data, 'borrow-check marker')
                require(kind == 'FakeRead', 'unsupported borrow-check marker')
                self.local(place)
            elif tag == 'Assign':
                assignment = array(data, 'assignment')
                require(len(assignment) == 2, 'bad assignment')
                self.local(assignment[0])
                self.validate_rvalue(assignment[1])
            elif tag == 'Switch':
                sw = table(data, 'switch')
                require(set(sw) == {'data', 'branches'}, 'unsupported switch fields')
                mapping = table(sw.get('data'), 'switch data')
                require(set(mapping) == {'scrutinee', 'branches', 'fallback'}, 'unsupported switch data')
                scrutinee_tag, operand = tagged(mapping.get('scrutinee'), 'switch scrutinee')
                require(scrutinee_tag == 'Value', 'unsupported switch scrutinee')
                self.validate_operand(operand)
                cases = array(mapping.get('branches'), 'switch mapping')
                require(len(cases) == 1, 'unexpected switch mapping')
                case = array(cases[0], 'boolean case')
                require(len(case) == 2 and self.literal(case[0]) is False and case[1] == 1
                        and mapping.get('fallback') == 0, 'unexpected boolean switch mapping')
                branches = array(sw.get('branches'), 'switch branches')
                require(len(branches) == 2, 'only boolean switches are supported')
                for branch in branches:
                    self.validate_block(self.statements(branch))
            else:
                raise FrontendError(f'unsupported statement: {tag}')

    def emit(self, statements: list[dict[str, Json]], env: dict[int, Node], pending: int | None = None) -> Node:
        require(bool(statements), 'control flow ends without a return')
        statement, *rest = statements
        value = statement.get('kind')
        if value == 'Return':
            require(pending is None, 'comparison was not consumed by its switch')
            require(0 in env, 'return local is uninitialized')
            return Node('ret', (expression(env[0]),))
        tag, data = tagged(value, 'statement kind')
        if tag in {'StorageLive', 'StorageDead'}:
            updated = dict(env)
            updated.pop(natural(data, 'storage local'), None)
            return self.emit(rest, updated, pending)
        if tag == 'Borrowck':
            return self.emit(rest, env, pending)
        require(pending is None or tag == 'Switch', 'comparison must be immediately consumed by its switch')
        if tag == 'Assign':
            assignment = array(data, 'assignment')
            identifier = self.local(assignment[0])
            node, bind = self.assigned(assignment[1], env)
            if bind:
                shifted = {key: item.shift() for key, item in env.items()}
                shifted[identifier] = Node('var', (0,))
                return Node('letE', (node, self.emit(rest, shifted)))
            updated = {**env, identifier: node}
            return self.emit(rest, updated, identifier if node.kind in {'ge', 'gt'} else None)
        require(tag == 'Switch', 'unsupported executable statement')
        require(pending is not None, 'switch did not immediately follow a comparison')
        condition, yes, no = self.switch(data, env)
        sw_data = table(table(data, 'switch').get('data'), 'switch data')
        _, operand = tagged(sw_data.get('scrutinee'), 'scrutinee')
        operand_tag, operand_data = tagged(operand, 'condition operand')
        require(operand_tag == 'Move' and self.local(operand_data) == pending, 'switch consumed another comparison')
        return Node('ite', (condition, self.emit(yes + rest, dict(env)), self.emit(no + rest, dict(env))))

    def evaluate_constant(self, declaration: dict[str, Json]) -> int:
        body = self.body(declaration)
        locals_ = table(body.get('locals'), 'constant locals')
        require(locals_.get('arg_count') == 0, 'constant initializer has arguments')
        statements = self.statements(body.get('body'))
        self.validate_block(statements)
        env: dict[int, Node] = {}
        returned: int | None = None
        for statement in statements:
            value = statement.get('kind')
            if value == 'Return':
                require(0 in env and env[0].kind == 'lit', 'constant did not return a literal')
                returned = int(env[0].args[0])
                continue
            tag, data = tagged(value, 'constant statement')
            require(returned is None or tag in {'StorageLive', 'StorageDead', 'Borrowck'}, 'executable code after constant return')
            if tag in {'StorageLive', 'StorageDead', 'Borrowck'}:
                continue
            require(tag == 'Assign', 'unsupported constant control flow')
            assignment = array(data, 'constant assignment')
            identifier = self.local(assignment[0])
            node, _ = self.assigned(assignment[1], env)
            if node.kind in {'add', 'mul'}:
                left, right = node.args
                require(isinstance(left, Node) and isinstance(right, Node) and left.kind == right.kind == 'lit', 'nonliteral constant arithmetic')
                a, b = int(left.args[0]), int(right.args[0])
                value_ = a + b if node.kind == 'add' else a * b
                require(value_ <= U32_MAX, 'overflowing constant initializer')
                node = Node('lit', (value_,))
            require(node.kind == 'lit', 'unsupported constant value')
            env[identifier] = node
        require(returned is not None, 'constant initializer has no return')
        return int(returned)

    def program(self) -> Node:
        matches = [item for item in self.functions.values() if self.name(item) == SUBJECT]
        require(len(matches) == 1, 'subject function is missing or ambiguous')
        declaration = matches[0]
        body = self.body(declaration)
        signature = table(declaration.get('signature'), 'signature')
        require(signature.get('is_unsafe') is False and signature.get('is_variadic') is False and signature.get('abi') == 'Rust', 'unsupported function ABI')
        inputs = array(signature.get('inputs'), 'input types')
        require(len(inputs) == 3 and all(self.scalar_type(item) == 'U32' for item in inputs), 'subject must take three u32 arguments')
        require(self.scalar_type(signature.get('output')) == 'U32', 'subject must return u32')
        require(table(body.get('locals'), 'locals').get('arg_count') == 3, 'wrong argument locals')
        statements = self.statements(body.get('body'))
        self.validate_block(statements)
        return self.emit(statements, {index + 1: Node('var', (index,)) for index in range(3)})


def emit_program(document: Json) -> str:
    program = Frontend(document).program()
    return ('-- Generated by tools/sunstone.py from pinned Charon LLBC; do not edit.\n'
            '-- Copyright (c) 2026 The Billy Company.\n'
            'module\n\npublic import Pace.Semantics\n\n@[expose] public section\n\n'
            'namespace Pace.Pilots.Sunstone\n\n'
            'def program : Stmt :=\n  ' + program.lean() + '\n\nend Pace.Pilots.Sunstone\n')


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_source(snapshot: Path, production: Path | None, expected_sha256: str) -> None:
    require(digest(snapshot) == expected_sha256, 'source snapshot hash differs from its pinned identity')
    if production is not None:
        require(production.read_bytes() == snapshot.read_bytes(), 'production source differs from the source snapshot')


def run(command: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    completed = subprocess.run(command, cwd=cwd, env={**os.environ, **(env or {})}, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120, check=False)
    require(completed.returncode == 0, f'command failed: {command!r}\n{completed.stdout}')
    return completed.stdout.strip()


def tracked_files() -> list[Path]:
    return [Path(__file__).resolve(), SOURCE / 'Cargo.toml', SOURCE / 'Cargo.lock', SOURCE / 'src/lib.rs', SOURCE / 'src/charref.rs',
            LLBC, PINS, PROGRAM, *sorted((LEAN / 'Extracted').glob('*.lean'))]


def manifest_data() -> dict[str, Json]:
    return {'schema': 1, 'subject': SUBJECT,
            'origin': {'repository': 'bonvoyage', 'path': 'sunstone/kernel/src/charref/mod.rs'},
            'costModel': 'visited checked-u32 AST nodes: literal, read, comparison, addition, multiplication, branch, binding, return; LLBC copies/storage markers are normalized away and named compile-time constants become literals',
            'files': {str(path.relative_to(ROOT)): digest(path) for path in tracked_files()}}


def verify_artifacts(production: Path | None = None) -> None:
    expected = json.loads(MANIFEST.read_text())
    require(expected == manifest_data(), 'artifact manifest is stale')
    files = table(table(expected, 'manifest').get('files'), 'manifest files')
    source_key = str((SOURCE / 'src/charref.rs').relative_to(ROOT))
    source_hash = files.get(source_key)
    require(isinstance(source_hash, str), 'source identity is missing')
    verify_source(SOURCE / 'src/charref.rs', production, str(source_hash))
    generated = emit_program(json.loads(LLBC.read_text()))
    require(PROGRAM.read_text() == generated, 'generated program differs from LLBC')


def reproduce(tool_dir: Path, check: bool, production: Path | None) -> None:
    pins = table(json.loads(PINS.read_text()), 'pins')
    require(run([str(tool_dir / 'charon'), 'version'], ROOT) == pins.get('charonVersion'), 'Charon version mismatch')
    require(run([str(tool_dir / 'aeneas'), '-version'], ROOT) == pins.get('aeneasVersion'), 'Aeneas version mismatch')
    for name, sha in table(pins.get('files'), 'pinned tools').items():
        require(digest(tool_dir / name) == sha, f'tool hash mismatch: {name}')
    rust_toolchain = pins.get('rustToolchain')
    require(isinstance(rust_toolchain, str), 'Rust toolchain pin is missing')
    run(['rustup', 'run', str(rust_toolchain), 'rustc', '--version'], ROOT)
    if production is not None:
        require(production.read_bytes() == (SOURCE / 'src/charref.rs').read_bytes(), 'production source differs from snapshot')
    with tempfile.TemporaryDirectory(prefix='pace-sunstone-') as temporary:
        scratch = Path(temporary)
        stage = scratch / 'source'
        shutil.copytree(SOURCE, stage, ignore=shutil.ignore_patterns('target', '.git', '__pycache__'))
        llbc = scratch / 'sunstone_cost_pilot.llbc'
        run([str(tool_dir / 'charon'), 'cargo', '--preset=aeneas', '--error-on-warnings', '--dest-file', str(llbc)],
            stage, {'CARGO_BUILD_JOBS': '2', 'CARGO_TARGET_DIR': str(scratch / 'target'),
                    'RUSTUP_TOOLCHAIN': str(rust_toolchain)})
        output = scratch / 'generated'
        output.mkdir()
        run([str(tool_dir / 'aeneas'), '-backend', 'lean', '-split-files', '-dest', str(output),
             '-subdir', 'Pace/Pilots/Sunstone/Extracted', '-no-progress-bar', '-warnings-as-errors',
             '-abort-on-error', str(llbc)], ROOT)
        program = emit_program(json.loads(llbc.read_text()))
        results = {LLBC: llbc.read_bytes(), PROGRAM: program.encode()}
        generated = output / 'Pace/Pilots/Sunstone/Extracted'
        require({path.name for path in generated.iterdir()} == {'Funs.lean', 'Types.lean'}, 'unexpected Aeneas files')
        for path in generated.iterdir():
            results[LEAN / 'Extracted' / path.name] = path.read_bytes()
        if check:
            for target, content in results.items():
                require(target.read_bytes() == content, f'fresh extraction differs: {target.relative_to(ROOT)}')
            verify_artifacts(production)
        else:
            for target, content in results.items():
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(content)
            MANIFEST.write_text(json.dumps(manifest_data(), indent=2) + '\n')


def discover_tools(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    configured = os.environ.get('PACE_AENEAS_TOOL_DIR')
    if configured:
        return Path(configured).resolve()
    pins = table(json.loads(PINS.read_text()), 'pins')
    release = str(pins.get('aeneasVersion')).removeprefix('aeneas ')
    sibling = ROOT.parent / 'bonvoyage/.local/sunstone/tools' / ('aeneas-' + release)
    if sibling.is_dir():
        return sibling
    charon = shutil.which('charon')
    aeneas = shutil.which('aeneas')
    if charon and aeneas and Path(charon).parent == Path(aeneas).parent:
        return Path(charon).parent
    raise FrontendError('pinned translation tools not found; use --tool-dir or PACE_AENEAS_TOOL_DIR')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tool-dir', type=Path, help='directory containing the pinned Charon and Aeneas binaries')
    parser.add_argument('--production-source', type=Path, help='also require byte equality with the current production module')
    parser.add_argument('--check', action='store_true', help='re-extract and reject drift instead of updating artifacts')
    parser.add_argument('--verify', action='store_true', help='verify stored identities and LLBC-to-program generation without invoking tools')
    args = parser.parse_args()
    try:
        if args.verify:
            require(not args.check and args.tool_dir is None, '--verify does not invoke extraction tools')
            verify_artifacts(args.production_source)
        else:
            reproduce(discover_tools(args.tool_dir), args.check, args.production_source)
    except (FrontendError, OSError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f'sunstone: {error}\n')
    print('Sunstone source identity, LLBC translation and generated program verified.' if args.verify or args.check else 'Sunstone extraction artifacts generated.')


if __name__ == '__main__':
    main()
