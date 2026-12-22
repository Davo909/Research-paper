# Lean proofs

Cursor made the Lean proofs in `lean/`.

This repository is the formalization supplement for the note on one-observation and two-observation tests of two Bernoulli comparisons. It does not contain the manuscript.

Lean `leanprover/lean4:v4.36.0`, recorded in `lean/lean-toolchain`. Mathlib `v4.36.0`, required in `lean/lakefile.toml`.

From `lean/`:

```
lake build Testability TestabilityAnalysis
```

GitHub Actions runs that build on every push to `main`. The map from the note's results to checked declarations is [THEOREM_MAP.md](THEOREM_MAP.md). These files do not verify the note as a whole.
