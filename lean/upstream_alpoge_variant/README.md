# `EffectiveRothVariant.lean` — Upstream `project-11` (`Deicyde/alpoge-dec14`) Drop-In Variant

**Status:** `[AWAITING FINAL LEAN v4.34.1 KERNEL RECEIPT]`

## Purpose & Anti-Cheat Import Boundary

`EffectiveRothVariant.lean` is an independent, non-trivial sharpening of `Statements/EffectiveRoth.lean` designed to drop directly into upstream `Deicyde/alpoge-dec14` at:

```text
Arithmetic/project-11/src/Statements/EffectiveRothVariant.lean
```

- **Strict cone isolation:** Imports **only** `Mathlib`, `P.M57823`, and `P.M51623`. It **never** imports `P.M00090`, `P.M45653`, `Statements.EffectiveRoth`, or `Statements.EffectiveRothProved`.
- **Toolchain match:** Pinned to `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, matching upstream `project-11`.

## What Changes vs. Upstream `EffectiveRoth`

By tightening the `P/M16800` admissibility split (`12 -> 8`) and keeping `Nat.log 2 e + 1` separate from `Nat.log 2 (e * (n + 1)) + 2` inside the `P/M00090` power-of-two rounding layer, `EffectiveRothVariant` lowers the threshold from:

- Upstream `EffectiveRoth`: `2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)`
- **`EffectiveRothVariant`:** `2 ^ (2 ^ 59 * (n + 1) ^ 6 * (Nat.log 2 e + 1) ^ 3 * (Nat.log 2 (e * (n + 1)) + 2) ^ 2)`

That yields a **`32x`** improvement in the leading constant (`2^59` vs `2^64`) and drops **three full powers of `log (n + 1)`** from the tower exponent asymptotically (`108x` smaller already at `e = 3, n = 0`).

## Verification Inside a Sandboxed `project-11` Checkout

```bash
# Run inside an isolated copy of Arithmetic/project-11 (never on bare-host mirrors):
cp EffectiveRothVariant.lean /path/to/sandbox/project-11/src/Statements/EffectiveRothVariant.lean
cd /path/to/sandbox/project-11
lake build Statements.EffectiveRothVariant Statements.EffectiveRoth
```

Expected `#print axioms`: standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorryAx`, zero `native_decide`.
