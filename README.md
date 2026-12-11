# Formalization supplement

Cursor made the Lean proofs in `lean/`.

This repository is the formalization supplement. It does not contain the manuscript.

Lean `leanprover/lean4:v4.36.0`, recorded in `lean/lean-toolchain`. Mathlib `v4.36.0`, required in `lean/lakefile.toml`.

From `lean/`:

```
lake build Testability TestabilityAnalysis
```

GitHub Actions runs that build on every push to `main`. The map from manuscript results to checked declarations is [THEOREM_MAP.md](THEOREM_MAP.md). Declarations that the map marks as not formalized are not checked here. These files do not verify the manuscript as a whole.
