# Execution model and source connection

Pace's v0 example asks a concrete question: how many selected operations can Sunstone's production `charref::accumulate` execute in a single call, and does the counted computation return the same value as the existing extracted Rust model?

There are two obligations. The Lean proofs relate two formal representations and establish resource bounds. The extraction check ties their generated inputs to a particular Rust source checkout. Neither obligation replaces the other.

## Supported language

The cost AST has the following forms:

| Layer | Forms | Meaning |
| --- | --- | --- |
| `Expr` | `lit`, `var`, `add`, `mul` | `u32` literals, variable reads and checked arithmetic |
| `Test` | `ge`, `gt`, `or` | Unsigned comparisons and short-circuit disjunction |
| `Stmt` | `ret`, `letE`, `ite` | Return, local binding and conditional execution |

Arithmetic uses checked `u32` behavior. A proof about a natural-number formula alone would not establish that the Rust operation cannot overflow. In this example the guards establish the required bounds before arithmetic is reached.

The `or` form evaluates its right side only when its left side is false. This distinction matters: replacing Rust `||` with an eager operation changes the evaluated path and its resource counts even if a particular input returns the same value.

This is a restricted operational semantics. It is not a model of the entire Rust language, compiler IR or processor. The adapter must reject constructs it cannot represent faithfully. Calls, loops, memory operations, casts or new operators require explicit support before they can appear in a certified example.

## Resources

The evaluator records a resource vector rather than assigning a hardware-independent duration to an operation. `Pace.Counted` instantiates CSLib's `TimeM` with `Pace.Cost`, a vector indexed by `Pace.Operation`. Each entered AST node charges its operation before its children are evaluated. Failure propagates left to right without discarding accumulated charges.

The charged coordinates are literals, reads, comparisons, additions, multiplications, control decisions, bindings and returns in the normalized AST. Both a short-circuit `or` node and a statement conditional charge a control decision. LLBC copies, storage markers and borrow-check markers are eliminated; a counted read is an AST variable evaluation, not every source read or machine copy. The model does not charge the Lean interpreter's bookkeeping, environment lookup implementation, heap allocation or runtime overhead.

A bound on one coordinate is not a bound on the vector's sum. In particular, “at most six comparisons and arithmetic operations combined” omits other charged work. `Pace.Cost.total` sums all coordinates, while `Pace.Cost.weighted` prices them with explicit natural-number weights. Any scalar cost should state its weights and include every relevant coordinate.

The comparison, addition and multiplication bounds for one `accumulate` call are:

| First returning path | Comparisons | Additions | Multiplications |
| --- | --- | --- | --- |
| `number >= OVERFLOW` | 1 | 0 | 0 |
| First guard false, `radix > 16` | 2 | 0 | 0 |
| First two guards false, `digit >= 16` | 3 | 0 | 0 |
| Arithmetic and final cap comparison | 4 | 1 | 1 |

These count evaluations in the model. They do not assert that the compiler emits this many instructions or hardware branches. Inlining, constant folding, instruction selection and conditional moves can all change the binary implementation.

## The Sunstone value contract

The production function has three `u32` parameters. If `number >= OVERFLOW`, `radix > 16` or `digit >= 16`, it immediately returns `OVERFLOW`. Otherwise it computes `next = number * radix + digit` and returns the smaller of `next` and `OVERFLOW`.

The guards establish:

```text
number < 0x110000
radix <= 16
digit < 16
number * radix + digit <= 17,825,791 < 2^32
```

Consequently the arithmetic path does not overflow, even without restricting the function's inputs to the tokenizer's usual radix of 10 or 16. The example's totality and equivalence claims cover all `u32` inputs.

`OVERFLOW` is defined in Rust from `SCALAR_MAX + 1`. That expression is evaluated as a constant rather than charged as a runtime operation. Aeneas can represent constant resolution using a checked monadic expression; that representation must not introduce a fictional runtime addition into the source cost model.

## Generation and proof

The example's source is the actual `sunstone/kernel/src/charref/mod.rs` module in the selected Leif source root. The exact whole module is staged in the `sunstone_cost_pilot` crate under `Pilots/Sunstone/Source`. Pinned Charon produces LLBC, stored under `Pilots/Sunstone/Artifacts`. The adapter translates the supported portion into the cost AST, while Aeneas produces a separate checked value representation from the same LLBC.

The cost program is generated as `Pace/Pilots/Sunstone/Program.lean`, defining `Pace.Pilots.Sunstone.program : Stmt`. Aeneas output lives under `Pace/Pilots/Sunstone/Extracted`. The staged crate isolates this pilot; it does not reproduce the entire production crate, its feature configuration or its compiled binary.

The Lean connection erases the resource accounting and relates the evaluator's returned value to Aeneas's extracted `charref.accumulate`. The cost contracts establish bounds on the counted execution, using the same generated program rather than a separately handwritten arithmetic formula.

This is stronger than showing that a handwritten implementation agrees with a few examples. It still relies on extraction and adaptation assumptions. Value equivalence alone would not establish charging coverage: an adapter that silently drops an expensive computation could preserve returned values while undercounting resources.

The adapter must therefore account for every relevant LLBC operation or reject the input. It binds arithmetic results so that reusing a temporary does not duplicate its arithmetic, and retains arithmetic whose result is discarded. Structural validation covers the whole selected body, including unsupported operations after a return. Regression tests exercise these omission cases, altered guards, constant mutations and unsupported operations. Passing those tests provides implementation evidence; it is not a theorem that the adapter handles every possible input correctly.

## Provenance and snapshots

Generated files describe a pinned snapshot. Source identity, extraction versions and generated artifact identities make the snapshot reviewable and allow regeneration checks. They do not turn tool output into a proof of faithful translation.

For a lightweight check of the stored manifest, frontend identity and generated program:

```sh
python3 tools/sunstone.py --verify
```

This reruns the LLBC adapter but does not invoke Charon or Aeneas. Before attributing the bounds to the current production checkout, run the fresh extraction check:

```sh
python3 tools/sunstone.py --check \
  --production-source ../bonvoyage/sunstone/kernel/src/charref/mod.rs
```

The fresh check requires the pinned extraction binaries and their Rust toolchain. `--tool-dir` overrides discovery; otherwise the tool checks `PACE_AENEAS_TOOL_DIR`, the sibling Leif checkout's pinned distribution and co-located commands on `PATH`. The chosen tools must match the recorded versions and binary hashes. It stages source in temporary storage, regenerates LLBC and Aeneas output, and compares the generated artifacts byte for byte. Charon's recorded source paths are relative to the staged crate; no extraction metadata is discarded to make a comparison pass.

A changed source file or dependency may require regeneration and renewed proof. The old theorem remains valid about its old formal inputs; its applicability to the changed production program must be established again. Do not update a recorded digest merely to suppress a source mismatch.

## Trust boundaries

| Component | Role | What is relied upon |
| --- | --- | --- |
| Lean kernel and imported foundations | Check formal statements and proof terms | The formal result follows from its stated definitions and assumptions |
| Charon and its Rust frontend | Translate production Rust into LLBC | LLBC faithfully represents the selected Rust source and configuration |
| Cost adapter | Translate supported LLBC into the counted AST | It preserves control flow and values and omits no charged operation |
| Aeneas | Produce the checked value model | The extracted value model faithfully represents the LLBC input |
| Source-check tooling | Regenerate and compare inputs and outputs | It checks the intended files, tool versions and artifacts |
| Rust compiler and runtime | Execute the production source | The built program implements the source under the selected build configuration |

The proof of value equivalence is checked in Lean. The general correctness of Charon, the adapter, Aeneas and the Rust compiler is not proved by this package. Source hashes and tool pins support provenance; they are not substitutes for those semantic assumptions.

## Timing and comparison limits

There is no wall-time guarantee in v0. A timing theorem would need another justified relation from modeled resources to execution time, including the concrete binary, processor, runtime and relevant environmental interference. Measuring one execution does not supply a universal upper bound on other executions.

Benchmarks can accompany the proof as empirical evidence. Their workload, build, machine, sampling procedure and uncertainty should remain visible. Formally checking arithmetic over benchmark results does not establish the authenticity of measurements or the statistical assumptions needed to generalize them.

Similarly, two upper bounds do not establish a speedup. If an old version has cost at most 100 and a new version at most 10, the old version could still cost 1 on the compared input. A claimed improvement requires a relational proof or adequate lower and upper bounds under a shared model and input contract.

The supported subset, source correspondence and interpretation of each resource coordinate are part of every claim. Extending any of them requires updating the model, adapter, proofs and checks together.
