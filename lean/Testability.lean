import Init.Grind.Ordered.Rat

/-!
Algebraic core of the corrected testability arguments, checked in Lean.

Checked here: padding at level `α ∈ (0, 1)`, the level-zero counterexample,
the natural-number Bernoulli inequality used by contamination, the margin
identity `δ/2`, the two-point total-variation value `(δ + ε) / 2`, the sign
restriction in the second-order atom, and the first-bin integral identity.
Sion's theorem and Lebesgue measure are applied in `TestabilityAnalysis.lean`,
which imports Mathlib. This file checks only the rational identities.
-/

namespace Testability

theorem inflate_null {α γ : Rat} (hγ : γ < 1) :
    (1 - (α - γ) / (1 - γ)) * γ + (α - γ) / (1 - γ) = α := by
  grind

theorem inflate_power {α γ e : Rat} (hγ : γ < 1) :
    (1 - (α - γ) / (1 - γ)) * e + (α - γ) / (1 - γ)
      = α + (e - γ) * (1 - (α - γ) / (1 - γ)) := by
  grind

theorem one_sub_t {α γ : Rat} (hγ : γ < 1) :
    1 - (α - γ) / (1 - γ) = (1 - α) / (1 - γ) := by
  grind

theorem inflate_strict {α γ e : Rat} (hα : α < 1) (hγ : γ ≤ α) (he : γ < e) :
    α < (1 - (α - γ) / (1 - γ)) * e + (α - γ) / (1 - γ) := by
  have hγ1 : γ < 1 := by grind
  have hid := inflate_power (α := α) (γ := γ) (e := e) hγ1
  have hfac : 1 - (α - γ) / (1 - γ) = (1 - α) / (1 - γ) := one_sub_t hγ1
  have hden : 0 < 1 - γ := by
    have : γ < 1 := hγ1
    grind
  have hnum : 0 < 1 - α := by grind
  have hpos : 0 < (1 - α) / (1 - γ) := by
    have hdiv : 0 < (1 - α) / (1 - γ) ↔ 0 * (1 - γ) < 1 - α :=
      Rat.lt_div_iff hden
    grind
  have hgap : 0 < e - γ := by grind
  have hprod : 0 < (e - γ) * ((1 - α) / (1 - γ)) := Rat.mul_pos hgap hpos
  have hpos_add : α < α + (e - γ) * ((1 - α) / (1 - γ)) := by
    have hzero : α + 0 < α + ((e - γ) * ((1 - α) / (1 - γ))) :=
      (Rat.add_lt_add_left).mpr hprod
    rwa [Rat.add_zero] at hzero
  have hid' :
      (1 - (α - γ) / (1 - γ)) * e + (α - γ) / (1 - γ)
        = α + (e - γ) * ((1 - α) / (1 - γ)) := by
    rw [hid, hfac]
  exact hid' ▸ hpos_add

theorem dilute_null {α γ : Rat} (hγ : γ ≠ 0) : (α / γ) * γ = α := by
  grind

theorem dilute_strict {α γ e : Rat} (hα : 0 < α) (hγ : 0 < γ) (he : γ < e) :
    α < (α / γ) * e := by
  have hmul : α * γ < α * e := Rat.mul_lt_mul_of_pos_left he hα
  have hdiv : α < (α * e) / γ := (Rat.lt_div_iff hγ).mpr hmul
  have hrew : (α * e) / γ = (α / γ) * e := by grind
  exact hrew ▸ hdiv

/-- A convex combination cannot exceed the larger of two expectations. -/
theorem convex_two {e1 e2 lam γ : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hb1 : e1 ≤ γ) (hb2 : e2 ≤ γ) :
    (1 - lam) * e1 + lam * e2 ≤ γ := by
  have hrew :
      (1 - lam) * e1 + lam * e2 - γ
        = (1 - lam) * (e1 - γ) + lam * (e2 - γ) := by
    grind
  have hc1 : 0 ≤ 1 - lam := by grind
  have hd1 : e1 - γ ≤ 0 := by grind
  have hd2 : e2 - γ ≤ 0 := by grind
  have hm1 : (1 - lam) * (e1 - γ) ≤ 0 := by
    have := Rat.mul_le_mul_of_nonneg_left hd1 hc1
    simpa [Rat.mul_zero] using this
  have hm2 : lam * (e2 - γ) ≤ 0 := by
    have := Rat.mul_le_mul_of_nonneg_left hd2 h0
    simpa [Rat.mul_zero] using this
  have hsum : (1 - lam) * (e1 - γ) + lam * (e2 - γ) ≤ 0 := by
    have hleft :
        (1 - lam) * (e1 - γ) + lam * (e2 - γ) ≤ 0 + lam * (e2 - γ) :=
      (Rat.add_le_add_right).mpr hm1
    have hright : 0 + lam * (e2 - γ) ≤ 0 + 0 := (Rat.add_le_add_left).mpr hm2
    have := Rat.le_trans hleft hright
    simpa [Rat.zero_add, Rat.add_zero] using this
  have : (1 - lam) * e1 + lam * e2 - γ ≤ 0 := hrew ▸ hsum
  grind

/-- A mean-zero nonnegative test on the fair coin is identically zero. -/
theorem alpha_zero_counterexample (φ1 φ2 : Rat)
    (h1 : 0 ≤ φ1) (h2 : 0 ≤ φ2) (havg : (φ1 + φ2) / 2 = 0) :
    φ1 = 0 ∧ φ2 = 0 := by
  grind

private theorem step_cmp (k n : Nat) :
    k * (k + (n + 1)) ≤ (k + n) * (k + 1) := by
  have h1 : k * (k + (n + 1)) = k * (k + n) + k := by
    rw [← Nat.add_assoc k n 1, Nat.mul_add, Nat.mul_one]
  have h2 : (k + n) * k = k * (k + n) := Nat.mul_comm (k + n) k
  have h3 : (k + n) * (k + 1) = (k + n) * k + (k + n) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h4 : (k + n) * k + (k + n) = k * (k + n) + k + n := by
    rw [h2, Nat.add_assoc]
  have h5 : (k + n) * (k + 1) = k * (k + n) + k + n := h3.trans h4
  rw [h1, h5]
  exact Nat.le_add_right _ n

theorem bernoulli_nat (n m : Nat) (hn : n ≤ m) :
    (m - n) * m ^ n ≤ (m - 1) ^ n * m := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn' : n ≤ m := by omega
    have ih' := ih hn'
    have hcmp : (m - (n + 1)) * m ≤ (m - 1) * (m - n) := by
      have hk : m = (m - (n + 1)) + (n + 1) := (Nat.sub_add_cancel hn).symm
      have h1 : m - 1 = (m - (n + 1)) + n := by
        omega
      have h2 : m - n = (m - (n + 1)) + 1 := by
        omega
      rw [h1, h2]
      have hgoal := step_cmp (m - (n + 1)) n
      rwa [← hk] at hgoal
    have hscale : (m - (n + 1)) * m * m ^ n ≤ (m - 1) * (m - n) * m ^ n :=
      Nat.mul_le_mul_right (m ^ n) hcmp
    have hIH : (m - 1) * ((m - n) * m ^ n) ≤ (m - 1) * ((m - 1) ^ n * m) :=
      Nat.mul_le_mul_left (m - 1) ih'
    have hleft :
        (m - (n + 1)) * m ^ (n + 1) = (m - (n + 1)) * m * m ^ n := by
      rw [Nat.pow_succ]
      ac_rfl
    have hmid :
        (m - 1) * (m - n) * m ^ n = (m - 1) * ((m - n) * m ^ n) := by
      ac_rfl
    have hright :
        (m - 1) * ((m - 1) ^ n * m) = (m - 1) ^ (n + 1) * m := by
      rw [Nat.pow_succ]
      ac_rfl
    have h1 : (m - (n + 1)) * m ^ (n + 1) ≤ (m - 1) * ((m - n) * m ^ n) := by
      rw [hleft, ← hmid]
      exact hscale
    have h2 : (m - 1) * ((m - n) * m ^ n) ≤ (m - 1) ^ (n + 1) * m := by
      rw [← hright]
      exact hIH
    exact Nat.le_trans h1 h2

theorem margin_gap (δ : Rat) : ((1 + δ) / 2) - (1 / 2) = δ / 2 := by
  grind

theorem two_point_gap (δ ε : Rat) :
    ((1 + δ) / 2) - ((1 - ε) / 2) = (δ + ε) / 2 := by
  grind

/-- For `y ≤ 0` and `z ≤ y`, `y - z` is nonnegative and at most `|z| = -z`. -/
theorem positive_part_bound {y z : Rat} (hy : y ≤ 0) (hz : z ≤ y) :
    0 ≤ y - z ∧ y - z ≤ -z := by
  grind

theorem first_bin_integral (p y t : Rat) :
    p * (y - t) = p * y - p * t := by
  grind

/-- A separating statistic of range length 1 produces total-variation distance
at least the gap of its expectations. -/
theorem statistic_gap {eP eQ : Rat} (h : eQ + δ ≤ eP) :
    δ ≤ eP - eQ := by
  grind

end Testability
