# Theorem map

Cursor made the Lean proofs in `lean/`. This file maps the manuscript's results to the declarations those proofs check. A row that says "not formalized" is not checked by building this repository.

The manuscript numbers theorems, lemmas, and propositions with one counter. Lean `leanprover/lean4:v4.36.0`. Mathlib `v4.36.0`.

| Manuscript | What the Lean files check | What they do not check |
| --- | --- | --- |
| Theorem 1, finite-space convex hull | Padding identities `inflate_null`, `inflate_power`, `inflate_strict`, `dilute_null`, `dilute_strict`, `convex_two`, and the real versions `inflate_null_real`, `inflate_power_real`, `inflate_strict_real`, `dilute_null_real`, `dilute_strict_real`, `real_padding` | The projection argument as a single theorem |
| Lemma 2, level 0 and level 1 | `alpha_zero_counterexample` | |
| Theorem 3, closed convex hull prevents power above the level | `convex_two`, the two-point case of the convex bound | The argument on a general measurable space |
| Theorem 4, countable subfamily and positive distance | `finite_sion_saddle`, `finite_sion_test`, the finite-space application of Sion's theorem | The weak-star argument on a general dominated space |
| Theorem 5, Lebesgue measure against Dirac measures | `lebesgue_dirac_obstruction` and the finite-atom facts `unitLebesgue_real_univ`, `volume_finset_zero`, `unitInterval_minus_finset`, `dirac_complement_real_zero`, `lebesgue_integral_le_sSup` | The obstruction is checked for every finite set of atoms, not written as one statement about the whole Dirac family |
| Theorem 6, vanishing contamination | `contamination_scalar`, `mixture_integral_ge` | The n-fold product expansion |
| Theorem 7, robust first-order dominance | `fosd_atom_reverses`, `first_bin_integral` | The n-fold product expansion used to pass from one observation to the sample |
| Theorem 8, robust second-order dominance | `positive_part_bound`, `positive_part_bound_real`, `posPart_integral_le_negPart`, `posPart_tendsto_zero` | The same n-fold expansion |
| Theorem 9, pointwise and uniform testability | The finite-space saddle point above | The minimax argument on a general dominated space |
| Theorem 10, fixed margin and product-law distance | `margin_gap`, `margin_expectation`, `margin_level_power`<br>`margin_padded_null`, `margin_padded_power`, `margin_power_exceeds_one`<br>`statistic_gap`<br>`two_point_gap` and `two_point_distance` check the dependent pair that attains δ/2.<br>`margin_constant_sharp` checks that this joint-law bound is strictly below δ.<br>`tv_ge_kappa` checks that κ(δ) is a lower bound for every independent Bernoulli pair with q − p ≥ δ against every independent pair with u ≥ v.<br>`kappa_corner_low` and `kappa_corner_high` check equality at (0, δ). `kappa_corner_low_reflect` and `kappa_corner_high_reflect` check equality at (1 − δ, 1). | |
| Theorem 11, bounded and unbounded functionals | `statistic_gap`, `bounded_gap` | The richness argument that an unrestricted strict inequality need not have a uniform gap |
| Proposition 12, restrictions | No declaration | The proposition |
| Proposition 13, quantiles | `quantile_gt_iff_cdf_lt`, `stoch_dom_of_ae_le` | |
| Proposition 14, variance under contamination | `mixture_variance_identity`, `mixture_variance_lower`, `mixture_variance_unbounded`, `exists_atom_second_moment_gt` | |
| Proposition 15, variance convex hull | `two_point_var`, `two_point_fair`, `two_point_endpoint_gap`, `two_point_mid_gap`, `two_point_midpoint`, `two_point_hull_distance`, `two_point_contamination_gap` | Which other satisfying pairs lie outside the hull |
| Appendix, likelihood-ratio and hazard-rate order | `lr_sign_integral`, `hazard_survival_step` | The proposition as a whole |

`AreaLayer` and `CoverageEnergy` are libraries in the same Lake package. They are not part of this map, and the build does not compile them.

Building the two libraries does not verify the manuscript as a whole.
