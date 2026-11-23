# Copyright (c) 2026 The Billy Company.

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from collections.abc import Iterator
from pathlib import Path

from tools import sunstone


Json = sunstone.Json
ROOT = Path(__file__).resolve().parents[1]
LLBC = ROOT / "Pilots/Sunstone/Artifacts/sunstone_cost_pilot.llbc"
SOURCE = ROOT / "Pilots/Sunstone/Source/src/charref.rs"


def object_value(value: Json) -> dict[str, Json]:
    if not isinstance(value, dict):
        raise AssertionError("expected an object in the real LLBC fixture")
    return value


def array_value(value: Json) -> list[Json]:
    if not isinstance(value, list):
        raise AssertionError("expected an array in the real LLBC fixture")
    return value


def objects(value: Json) -> Iterator[dict[str, Json]]:
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from objects(child)
    elif isinstance(value, list):
        for child in value:
            yield from objects(child)


def function(document: Json, name: str = "accumulate") -> dict[str, Json]:
    translated = object_value(object_value(document)["translated"])
    for declaration in array_value(translated["fun_decls"]):
        if declaration is None:
            continue
        candidate = object_value(declaration)
        metadata = object_value(candidate["item_meta"])
        path = array_value(metadata["name"])
        if path[-1] == {"Ident": [name, 0]}:
            return candidate
    raise AssertionError(f"missing {name} in the real LLBC fixture")


def body(document: Json, name: str = "accumulate") -> dict[str, Json]:
    structured = object_value(object_value(function(document, name)["body"])["Structured"])
    return object_value(structured["body"])


def binary(document: Json, operator: Json) -> list[Json]:
    for node in objects(body(document)):
        if "BinaryOp" in node:
            operation = array_value(node["BinaryOp"])
            if operation[0] == operator:
                return operation
    raise AssertionError(f"missing binary operation {operator!r} in fixture")


def statement(kind: Json) -> Json:
    return {"span": {"Deduplicated": 46}, "id": 100000, "kind": kind, "comments_before": []}


class SunstoneFrontendTests(unittest.TestCase):
    def setUp(self) -> None:
        self.document: Json = json.loads(LLBC.read_text())
        self.original_program = sunstone.emit_program(self.document)

    def test_real_arithmetic_temporaries_are_bound_once(self) -> None:
        program = self.original_program
        self.assertEqual(program.count(".mul "), 1)
        self.assertEqual(program.count(".add "), 1)
        self.assertEqual(program.count(".letE "), 2)

    def test_unsupported_operations_after_return_are_not_silently_ignored(self) -> None:
        assignment = next(
            node for node in objects(body(self.document))
            if "Assign" in node
            and isinstance(array_value(node["Assign"])[1], dict)
            and object_value(array_value(node["Assign"])[1]).get("BinaryOp")
            == binary(self.document, {"Mul": "Panic"})
        )
        unsupported_assignment = copy.deepcopy(assignment)
        rvalue = object_value(array_value(unsupported_assignment["Assign"])[1])
        array_value(rvalue["BinaryOp"])[0] = {"Div": "Panic"}
        kinds: list[Json] = [
            {"Call": {"func": "unmodeled_expensive_helper"}},
            {"Assign": unsupported_assignment["Assign"]},
        ]
        for kind in kinds:
            with self.subTest(kind=next(iter(object_value(kind)))):
                document = copy.deepcopy(self.document)
                statements = array_value(body(document)["statements"])
                self.assertEqual(object_value(statements[-1])["kind"], "Return")
                statements.append(statement(kind))
                with self.assertRaises(sunstone.FrontendError):
                    sunstone.emit_program(document)

    def test_loop_hidden_inside_nested_branch_is_rejected(self) -> None:
        switch = next(node for node in objects(body(self.document)) if "Switch" in node)
        branch = object_value(array_value(object_value(switch["Switch"])["branches"])[0])
        array_value(branch["statements"]).append(statement({"Loop": {"statements": []}}))
        with self.assertRaises(sunstone.FrontendError):
            sunstone.emit_program(self.document)

    def test_unsupported_arithmetic_operator_is_rejected(self) -> None:
        binary(self.document, {"Mul": "Panic"})[0] = {"Div": "Panic"}
        with self.assertRaises(sunstone.FrontendError):
            sunstone.emit_program(self.document)

    def test_wrapping_arithmetic_cannot_use_checked_semantics(self) -> None:
        binary(self.document, {"Mul": "Panic"})[0] = {"Mul": "Wrap"}
        with self.assertRaises(sunstone.FrontendError):
            sunstone.emit_program(self.document)

    def test_changed_guard_changes_the_generated_program(self) -> None:
        original = self.original_program
        binary(self.document, "Ge")[0] = "Gt"
        changed = sunstone.emit_program(self.document)
        self.assertNotEqual(changed, original)
        self.assertEqual(changed.count(".ge "), original.count(".ge ") - 1)
        self.assertEqual(changed.count(".gt "), original.count(".gt ") + 1)

    def test_constant_initializer_changes_are_not_replaced_by_a_template(self) -> None:
        original = self.original_program
        literal = next(
            node for node in objects(body(self.document, "SCALAR_MAX"))
            if node.get("Unsigned") == ["U32", "1114111"]
        )
        literal["Unsigned"] = ["U32", "1114110"]
        self.assertNotEqual(sunstone.emit_program(self.document), original)

    def test_discarded_arithmetic_is_still_charged(self) -> None:
        original = self.original_program
        multiply_assignment = next(
            node for node in objects(body(self.document))
            if "Assign" in node
            and isinstance(array_value(node["Assign"])[1], dict)
            and object_value(array_value(node["Assign"])[1]).get("BinaryOp")
            == binary(self.document, {"Mul": "Panic"})
        )
        destination = copy.deepcopy(array_value(multiply_assignment["Assign"])[0])
        argument: Json = {"Move": {"kind": {"Local": 1}, "ty": {"Deduplicated": 26}}}
        zero: Json = {
            "Const": {"Value": [100000, [
                {"Integer": {"Unsigned": ["U32", "0"]}}, {"Deduplicated": 26}
            ]]}
        }
        added_operation: Json = {"Assign": [
            destination, {"BinaryOp": [{"Add": "Panic"}, argument, zero]}
        ]}
        statements = array_value(body(self.document)["statements"])
        allocation = next(
            index for index, node in enumerate(statements)
            if object_value(node)["kind"] == {"StorageLive": 14}
        )
        statements.insert(allocation + 1, statement(added_operation))
        changed = sunstone.emit_program(self.document)
        self.assertNotEqual(changed, original)
        self.assertEqual(changed.count(".add "), original.count(".add ") + 1)
        self.assertEqual(changed.count(".letE "), original.count(".letE ") + 1)

    def test_source_check_rejects_changed_production_body(self) -> None:
        source = SOURCE.read_bytes()
        expected = hashlib.sha256(source).hexdigest()
        with tempfile.TemporaryDirectory() as directory:
            production = Path(directory) / "charref.rs"
            production.write_bytes(source)
            sunstone.verify_source(SOURCE, production, expected)
            changed = source.replace(b"number * radix + digit", b"number + radix + digit", 1)
            self.assertNotEqual(changed, source)
            production.write_bytes(changed)
            with self.assertRaises(sunstone.FrontendError):
                sunstone.verify_source(SOURCE, production, expected)

    def test_source_check_rejects_changed_stored_snapshot(self) -> None:
        source = SOURCE.read_bytes()
        expected = hashlib.sha256(source).hexdigest()
        with tempfile.TemporaryDirectory() as directory:
            snapshot = Path(directory) / "charref.rs"
            snapshot.write_bytes(source)
            sunstone.verify_source(snapshot, None, expected)
            snapshot.write_bytes(source + b"\n// changed snapshot\n")
            with self.assertRaises(sunstone.FrontendError):
                sunstone.verify_source(snapshot, None, expected)


if __name__ == "__main__":
    unittest.main()
