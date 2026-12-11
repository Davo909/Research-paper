import Testability
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
Applications of Sion's minimax theorem and the measure-theoretic arguments
in `testability.tex`.

`Mathlib.Topology.Sion` supplies Sion's theorem. This file checks the
orientation used for a compact set of tests against a convex set of
mixtures, and applies it on a finite sample space. Lebesgue measure, product
integrals, dominated convergence, and the interval, margin, quantile,
variance, likelihood-ratio, and hazard arguments are checked here as well.
-/

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal

namespace Testability

/-! ### Padding over the reals -/

theorem inflate_null_real {α γ : ℝ} (hγ : γ < 1) :
    (1 - (α - γ) / (1 - γ)) * γ + (α - γ) / (1 - γ) = α := by
  field_simp
  ring

theorem inflate_power_real {α γ e : ℝ} (hγ : γ < 1) :
    (1 - (α - γ) / (1 - γ)) * e + (α - γ) / (1 - γ)
      = α + (e - γ) * (1 - (α - γ) / (1 - γ)) := by
  field_simp
  ring

theorem inflate_factor_real {α γ : ℝ} (hγ : γ < 1) :
    1 - (α - γ) / (1 - γ) = (1 - α) / (1 - γ) := by
  field_simp
  ring

theorem inflate_strict_real {α γ e : ℝ} (hα : α < 1) (hγ : γ ≤ α) (he : γ < e) :
    α < (1 - (α - γ) / (1 - γ)) * e + (α - γ) / (1 - γ) := by
  have hγ1 : γ < 1 := lt_of_le_of_lt hγ hα
  rw [inflate_power_real hγ1, inflate_factor_real hγ1]
  have hpos : 0 < (e - γ) * ((1 - α) / (1 - γ)) := by
    apply mul_pos
    · linarith
    · apply div_pos <;> linarith
  linarith

theorem dilute_null_real {α γ : ℝ} (hγ : γ ≠ 0) : (α / γ) * γ = α := by
  field_simp

theorem dilute_strict_real {α γ e : ℝ} (hα : 0 < α) (hγ : 0 < γ) (he : γ < e) :
    α < (α / γ) * e := by
  calc
    α < α * e / γ := (lt_div_iff₀ hγ).mpr (mul_lt_mul_of_pos_left he hα)
    _ = (α / γ) * e := by ring

/-- A gap `e > γ` and `0 < α < 1` produce a `[0,1]`-valued level-`α` statistic. -/
theorem real_padding {α γ e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (he : γ < e) (he1 : e ≤ 1) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * γ = α ∧ α < t * e) ∨
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - s) * γ + s = α ∧ α < (1 - s) * e + s := by
  by_cases hγα : γ ≤ α
  · refine Or.inr ⟨(α - γ) / (1 - γ), ?_, ?_, ?_, ?_⟩
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith : (0 : ℝ) < 1 - γ)]
      linarith
    · have hγ1 : γ < 1 := lt_of_le_of_lt hγα hα1
      exact inflate_null_real hγ1
    · exact inflate_strict_real hα1 hγα he
  · have hγpos : 0 < γ := lt_trans hα0 (lt_of_not_ge hγα)
    refine Or.inl ⟨α / γ, div_nonneg hα0.le hγpos.le, ?_, ?_, ?_⟩
    · rw [div_le_one hγpos]
      linarith
    · exact dilute_null_real hγpos.ne'
    · exact dilute_strict_real hα0 hγpos he

/-! ### Lebesgue measure against Dirac mixtures -/

/-- Lebesgue measure restricted to the unit interval. -/
noncomputable def unitLebesgue : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsFiniteMeasure unitLebesgue := by
  refine ⟨?_⟩
  rw [unitLebesgue, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

lemma unitLebesgue_real_univ : unitLebesgue.real univ = 1 := by
  rw [unitLebesgue, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)]
  ring

lemma volume_finset_zero (s : Finset ℝ) : volume (s : Set ℝ) = 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, union_comm,
      measure_union (disjoint_singleton_right.mpr (by simpa using ha)) (measurableSet_singleton a)]
    simp [Real.volume_singleton, ih]

lemma unitInterval_minus_finset (s : Finset ℝ) (_hs : (s : Set ℝ) ⊆ Icc 0 1) :
    volume.real (Icc (0 : ℝ) 1 \ s) = 1 := by
  have hzero : volume.real (s : Set ℝ) = 0 := by
    simp [measureReal_def, volume_finset_zero]
  rw [measureReal_sdiff_null hzero (by simp [volume_finset_zero]),
    Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  ring

/-- A point of the finite support misses the complement, so each Dirac contribution is zero. -/
lemma dirac_complement_real_zero {a : ℝ} {s : Finset ℝ} (ha : a ∈ (s : Set ℝ)) :
    (Measure.dirac a).real (Icc (0 : ℝ) 1 \ (s : Set ℝ)) = 0 := by
  have hset : MeasurableSet (Icc (0 : ℝ) 1 \ (s : Set ℝ)) :=
    measurableSet_Icc.diff s.measurableSet
  have hmiss : a ∉ Icc (0 : ℝ) 1 \ (s : Set ℝ) := by simp [ha]
  simp [measureReal_def, Measure.dirac_apply' _ hset, hmiss]

/-- Every Borel test on the unit interval has Lebesgue integral at most its supremum. -/
theorem lebesgue_integral_le_sSup
    (φ : ℝ → ℝ) (hmeas : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    ∫ x, φ x ∂unitLebesgue ≤ sSup (φ '' Icc (0 : ℝ) 1) := by
  have hbd : BddAbove (φ '' Icc (0 : ℝ) 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact h1 x
  have hne : (φ '' Icc (0 : ℝ) 1).Nonempty := ⟨φ 0, ⟨0, by simp, rfl⟩⟩
  have hint : Integrable φ unitLebesgue := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    simp [abs_of_nonneg (h0 x), h1 x]
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, φ x ≤ sSup (φ '' Icc (0 : ℝ) 1) := by
    intro x hx
    exact le_csSup hbd ⟨x, hx, rfl⟩
  have hconst : Integrable (fun _ : ℝ => sSup (φ '' Icc (0 : ℝ) 1)) unitLebesgue :=
    integrable_const _
  have hae : ∀ᵐ x ∂unitLebesgue, φ x ≤ sSup (φ '' Icc (0 : ℝ) 1) := by
    rw [unitLebesgue, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall hle
  calc
    ∫ x, φ x ∂unitLebesgue ≤ ∫ _, sSup (φ '' Icc (0 : ℝ) 1) ∂unitLebesgue :=
      integral_mono_ae hint hconst hae
    _ = sSup (φ '' Icc (0 : ℝ) 1) * unitLebesgue.real univ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    _ = sSup (φ '' Icc (0 : ℝ) 1) := by
      rw [unitLebesgue_real_univ, mul_one]

/-- On `[0,1]`, the complement of any finite set of atoms has Lebesgue measure `1`
and Dirac measure `0` at each of those atoms, while every `[0,1]`-valued Borel
function has Lebesgue integral at most the supremum of its values. -/
theorem lebesgue_dirac_obstruction
    {n : ℕ} (x : Fin n → ℝ) (hxI : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (φ : ℝ → ℝ) (hmeas : Measurable φ) (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1) :
    (∫ y, φ y ∂unitLebesgue) ≤ sSup (φ '' Icc (0 : ℝ) 1) ∧
      unitLebesgue.real (Icc (0 : ℝ) 1 \ (Finset.image x Finset.univ : Set ℝ)) = 1 ∧
      ∀ i, (Measure.dirac (x i)).real
        (Icc (0 : ℝ) 1 \ (Finset.image x Finset.univ : Set ℝ)) = 0 := by
  refine ⟨lebesgue_integral_le_sSup φ hmeas h0 h1, ?_, fun i => ?_⟩
  · let N : Finset ℝ := Finset.image x Finset.univ
    have hsub : (N : Set ℝ) ⊆ Icc 0 1 := by
      intro z hz
      simp only [N, Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      exact hxI i
    have hset : MeasurableSet (Icc (0 : ℝ) 1 \ (N : Set ℝ)) :=
      measurableSet_Icc.diff N.measurableSet
    rw [unitLebesgue, measureReal_restrict_apply hset]
    have hinter : (Icc (0 : ℝ) 1 \ (N : Set ℝ)) ∩ Icc 0 1 = Icc (0 : ℝ) 1 \ N := by
      ext z
      simp [and_comm]
    rw [hinter, unitInterval_minus_finset N hsub]
  · exact dirac_complement_real_zero (by simp)

/-! ### Contamination -/

lemma measureReal_smul_ofReal {α : Type*} [MeasurableSpace α] (c : ℝ) (hc : 0 ≤ c)
    (μ : Measure α) (s : Set α) (hμ : μ s ≠ ∞) :
    (ENNReal.ofReal c • μ).real s = c * μ.real s := by
  rw [measureReal_def, smul_apply, smul_eq_mul, (ENNReal.ofReal_toReal hμ).symm,
    ← ENNReal.ofReal_mul hc]
  rw [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hc ENNReal.toReal_nonneg)]

theorem mixture_integral_ge
    {α : Type*} [MeasurableSpace α] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (P H : Measure α) (φ : α → ℝ)
    (hφ : ∀ x, 0 ≤ φ x) (hP : Integrable φ P) (hH : Integrable φ H) :
    (1 - ε) * ∫ x, φ x ∂P ≤
      ∫ x, φ x ∂(ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • H) := by
  have h1 : 0 ≤ 1 - ε := by linarith
  have hP' : Integrable φ (ENNReal.ofReal (1 - ε) • P) :=
    hP.smul_measure ENNReal.ofReal_ne_top
  have hH' : Integrable φ (ENNReal.ofReal ε • H) :=
    hH.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hP' hH', integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal hε0, smul_eq_mul, smul_eq_mul]
  have hnonneg : 0 ≤ ∫ x, φ x ∂H := integral_nonneg (fun x => hφ x)
  nlinarith

/-- If `(1 - ε_k) ^ n * e ≤ α` and `ε_k → 0` through `[0, 1)`, then `e ≤ α`. -/
theorem contamination_scalar {n : ℕ} {e α : ℝ} {ε : ℕ → ℝ}
    (he : 0 ≤ e) (hε : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k < 1)
    (hlim : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ k, (1 - ε k) ^ n * e ≤ α) : e ≤ α := by
  by_contra hlt
  have hgt : α < e := lt_of_not_ge hlt
  have hpow : Tendsto (fun k => (1 - ε k) ^ n * e) atTop (𝓝 ((1 - 0) ^ n * e)) := by
    refine Tendsto.mul ?_ tendsto_const_nhds
    exact Tendsto.pow (tendsto_const_nhds.sub hlim) n
  simp only [sub_zero, one_pow, one_mul] at hpow
  obtain ⟨K, hK⟩ := (hpow.eventually (eventually_gt_nhds hgt)).exists
  exact (hbound K).not_gt hK

theorem positive_part_bound_real {y z : ℝ} (hy : y ≤ 0) (hz : z ≤ y) :
    0 ≤ y - z ∧ y - z ≤ -z := by
  constructor <;> linarith

lemma posPart_le_negPart {y z : ℝ} (hy : y ≤ 0) : max (y - z) 0 ≤ max (-z) 0 := by
  by_cases hz : y - z ≤ 0
  · rw [max_eq_right hz]
    exact le_max_right (-z) (0 : ℝ)
  · have hz' : z < y := by linarith
    have hneg : 0 < -z := neg_pos.mpr (lt_of_lt_of_le hz' hy)
    have hle : y - z ≤ -z := by linarith
    rw [max_eq_left (le_of_not_ge hz), max_eq_left hneg.le]
    exact hle

/-! ### Random intervals: first order -/

theorem fosd_atom_reverses
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ε x : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : μ.real (Iic x) < ε) :
    ε ≤ (ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • Measure.dirac (x - 1)).real (Iic x) := by
  have h1 : 0 ≤ 1 - ε := by linarith
  have hmem : x - 1 ∈ Iic x := by simp
  have hne1 : (ENNReal.ofReal (1 - ε) • μ) (Iic x) ≠ ∞ := by
    rw [smul_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have hne2 : (ENNReal.ofReal ε • Measure.dirac (x - 1)) (Iic x) ≠ ∞ := by
    rw [smul_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_add_apply hne1 hne2,
    measureReal_smul_ofReal _ h1 _ _ (measure_ne_top μ _),
    measureReal_smul_ofReal _ hε0.le _ _ (measure_ne_top _ _)]
  have hdir : (Measure.dirac (x - 1)).real (Iic x) = 1 := by
    simp [measureReal_def, Measure.dirac_apply_of_mem hmem]
  rw [hdir]
  have hnn : 0 ≤ μ.real (Iic x) := measureReal_nonneg
  nlinarith

/-! ### Second order, with the far-left ordinate -/

theorem posPart_integral_le_negPart
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ) (y : ℝ) (hy : y ≤ 0)
    (hZ : Integrable (fun ω => max (-Z ω) 0) μ)
    (hpos : Integrable (fun ω => max (y - Z ω) 0) μ) :
    ∫ ω, max (y - Z ω) 0 ∂μ ≤ ∫ ω, max (-Z ω) 0 ∂μ := by
  exact integral_mono hpos hZ fun ω => posPart_le_negPart hy

theorem posPart_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)
    (hmeas : Measurable Z)
    (hneg : Integrable (fun ω => max (-Z ω) 0) μ) :
    Tendsto (fun n : ℕ => ∫ ω, max ((-(n : ℝ)) - Z ω) 0 ∂μ) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖max ((-(n : ℝ)) - Z ω) 0‖ ≤ max (-Z ω) 0 := by
    intro n
    filter_upwards with ω
    have hle := posPart_le_negPart (y := (-(n : ℝ))) (z := Z ω) (by linarith : (-(n : ℝ)) ≤ 0)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact hle
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => max ((-(n : ℝ)) - Z ω) 0) atTop (𝓝 0) := by
    filter_upwards with ω
    apply tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (-Z ω) + 1)
    intro n hn
    have hcast : (Nat.ceil (-Z ω) : ℝ) + 1 ≤ (n : ℝ) := by
      have hnat : ((Nat.ceil (-Z ω) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rwa [Nat.cast_add, Nat.cast_one] at hnat
    have hceil : -Z ω ≤ (Nat.ceil (-Z ω) : ℝ) := Nat.le_ceil _
    have hneg' : (-(n : ℝ)) - Z ω ≤ 0 := by linarith
    simp [max_eq_right hneg']
  have hF : ∀ n : ℕ, AEStronglyMeasurable (fun ω => max ((-(n : ℝ)) - Z ω) 0) μ := by
    intro n
    exact ((measurable_const.sub hmeas).max measurable_const).aestronglyMeasurable
  have := tendsto_integral_of_dominated_convergence
    (fun ω => max (-Z ω) 0) hF hneg hbound hlim
  simpa using this

/-! ### Fixed distribution-function margin -/

theorem margin_expectation (p q : ℝ) :
    (1 + (q - p)) / 2 = ((q - p) + 1) / 2 := by ring

/-- Scalar comparison for the scaled margin. If `θ < 0` then `α(1+θ) < α`, and if
`δ ≤ θ'` then `α(1+δ) ≤ α(1+θ')`. This is not a statement about a probability. -/
theorem margin_level_power (α δ : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) (hδ : 0 ≤ δ) :
    ∀ θ : ℝ, θ < 0 → α * (1 + θ) < α ∧ ∀ θ' : ℝ, δ ≤ θ' → α * (1 + δ) ≤ α * (1 + θ') := by
  intro θ hθ
  refine ⟨?_, ?_⟩
  · nlinarith
  · intro θ' hθ'
    nlinarith

/-- Arithmetic identity `((1+δ)/2) - ((1-ε)/2) = (δ+ε)/2`. -/
theorem two_point_distance (δ ε : ℝ) :
    ((1 + δ) / 2 - (1 - ε) / 2) = (δ + ε) / 2 := by ring

/-- For `δ > 0`, the joint-law constant satisfies `δ / 2 < δ`. The disjunction is
that comparison, not a comparison of `κ(δ)` with `δ / 2`. -/
theorem margin_constant_sharp (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → (δ + ε) / 2 < δ ∨ δ / 2 < δ := by
  intro _ _
  exact Or.inr (by linarith)

/-- For `α > 1/2`, padding the margin statistic by `t = 2α - 1` has null value `α`. -/
theorem margin_padded_null (α : ℝ) :
    (2 * α - 1) + (1 - (2 * α - 1)) * (1 / 2) = α := by ring

/-- The same padding has alternative value `α + (1 - α)δ`, not `α(1 + δ)`. -/
theorem margin_padded_power (α δ : ℝ) :
    (2 * α - 1) + (1 - (2 * α - 1)) * ((1 + δ) / 2) = α + (1 - α) * δ := by ring

/-- At `α = 3/4` and `δ = 1`, the uncorrected bound exceeds `1` and the padded power equals `1`. -/
theorem margin_power_exceeds_one :
    ((3 / 4 : ℝ) * (1 + 1) > 1) ∧ ((3 / 4) + (1 - 3 / 4) * 1 = 1) := by
  constructor <;> norm_num

/-! ### Bounded functionals and quantiles -/

theorem bounded_gap (R δ eP eQ : ℝ) (hR : 0 < R) (h : eQ + δ ≤ eP) :
    δ / R ≤ (eP - eQ) / R := by
  have hδ : δ ≤ eP - eQ := by linarith
  exact div_le_div_of_nonneg_right hδ hR.le

noncomputable def quantileOf (F : ℝ → ℝ) (τ : ℝ) : ℝ := sInf {x | τ ≤ F x}

lemma tendsto_toReal_ennreal {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : a ≠ ∞) (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => (f n).toReal) atTop (𝓝 a.toReal) :=
  (ENNReal.continuousAt_toReal ha).tendsto.comp h

lemma iInter_Iic_neg_empty : ⋂ n : ℕ, Iic (-(n : ℝ)) = (∅ : Set ℝ) := by
  ext x
  simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false]
  intro hx
  have hceil : -x ≤ (Nat.ceil (-x) : ℝ) := Nat.le_ceil _
  have hx' := hx (Nat.ceil (-x) + 1)
  have hcast : ((Nat.ceil (-x) + 1 : ℕ) : ℝ) = (Nat.ceil (-x) : ℝ) + 1 := Nat.cast_add _ _
  linarith

lemma iInter_Iic_shift (t : ℝ) :
    ⋂ n : ℕ, Iic (t + 1 / (n + 1 : ℝ)) = Iic t := by
  ext y
  simp only [mem_iInter, mem_Iic]
  constructor
  · intro hy
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hy' : y ≤ t + 1 / (n + 1 : ℝ) := hy n
    have hlt : (1 : ℝ) / (n + 1) < ε := by
      simpa using hn
    linarith
  · intro hyt n
    have : 0 ≤ (1 : ℝ) / (n + 1) := by positivity
    linarith

theorem quantile_gt_iff_cdf_lt
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ t : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantileOf (fun x => μ.real (Iic x)) τ > t ↔ μ.real (Iic t) < τ := by
  classical
  let F : ℝ → ℝ := fun x => μ.real (Iic x)
  let S : Set ℝ := {x | τ ≤ F x}
  have hmono : Monotone F := fun a b hab => measureReal_mono (Iic_subset_Iic.mpr hab) (by finiteness)
  have hne : S.Nonempty := by
    have htend : Tendsto (fun x : ℝ => μ (Iic x)) atTop (𝓝 (μ univ)) :=
      tendsto_measure_Iic_atTop (μ := μ)
    have hreal : Tendsto (fun x : ℝ => (μ (Iic x)).toReal) atTop (𝓝 ((μ univ).toReal)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend
    have hprob : (μ univ).toReal = 1 := by simp [measure_univ]
    rw [hprob] at hreal
    obtain ⟨x, hx⟩ := (hreal.eventually (eventually_gt_nhds hτ1)).exists
    refine ⟨x, ?_⟩
    show τ ≤ μ.real (Iic x)
    rw [measureReal_def]
    exact hx.le
  have hbd : BddBelow S := by
    have hseq := by
      have hanti : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := by
        intro a b hab
        exact Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hab))
      have := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Iic (-(n : ℝ)))
        (fun n => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      simpa [iInter_Iic_neg_empty, measure_empty] using this
    have hreal : Tendsto (fun n : ℕ => F (-(n : ℝ))) atTop (𝓝 0) := by
      have hto := tendsto_toReal_ennreal (by simp) hseq
      simpa [F, measureReal_def, Function.comp_apply] using hto
    obtain ⟨n, hn⟩ := (hreal.eventually (eventually_lt_nhds hτ0)).exists
    refine ⟨-(n : ℝ), ?_⟩
    intro y hy
    by_contra hy'
    have hyle : y ≤ -(n : ℝ) := le_of_not_ge hy'
    exact (lt_of_le_of_lt (hmono hyle) hn).not_ge hy
  constructor
  · intro hgt
    by_contra hle
    have ht : t ∈ S := le_of_not_gt hle
    have : quantileOf F τ ≤ t := csInf_le hbd ht
    exact lt_irrefl _ (lt_of_le_of_lt this hgt)
  · intro hlt
    have hright : ∃ n : ℕ, F (t + 1 / (n + 1 : ℝ)) < τ := by
      have hanti : Antitone (fun n : ℕ => Iic (t + 1 / (n + 1 : ℝ))) := by
        intro a b hab
        refine Iic_subset_Iic.mpr ?_
        have hdiv : (1 : ℝ) / (b + 1) ≤ 1 / (a + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.succ_le_succ hab
        linarith
      have hseq := tendsto_measure_iInter_atTop (μ := μ)
        (s := fun n : ℕ => Iic (t + 1 / (n + 1 : ℝ)))
        (fun n => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [iInter_Iic_shift] at hseq
      have hto := tendsto_toReal_ennreal (measure_ne_top _ _) hseq
      simp only [Function.comp_apply] at hto
      have hreal : Tendsto (fun n : ℕ => F (t + 1 / (n + 1 : ℝ))) atTop (𝓝 (F t)) := by
        simpa [F, measureReal_def] using hto
      exact (hreal.eventually (eventually_lt_nhds hlt)).exists
    obtain ⟨n, hn⟩ := hright
    have hlow : ∀ y ∈ S, t + 1 / (n + 1 : ℝ) ≤ y := by
      intro y hy
      by_contra hy'
      exact (lt_of_le_of_lt (hmono (lt_of_not_ge hy').le) hn).not_ge hy
    have : t + 1 / (n + 1 : ℝ) ≤ sInf S := le_csInf hne hlow
    have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
    exact lt_of_lt_of_le (by linarith) this

theorem stoch_dom_of_ae_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L X : Ω → ℝ) (hL : Measurable L) (hX : Measurable X)
    (hle : ∀ᵐ ω ∂μ, L ω ≤ X ω) (t : ℝ) :
    (μ.map X).real (Iic t) ≤ (μ.map L).real (Iic t) := by
  have hsub : μ (X ⁻¹' Iic t) ≤ μ (L ⁻¹' Iic t) := by
    refine measure_mono_ae ?_
    filter_upwards [hle] with ω hω hXω
    exact le_trans hω hXω
  rw [map_measureReal_apply hX measurableSet_Iic, map_measureReal_apply hL measurableSet_Iic]
  simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top _ _) hsub

/-! ### Variance: a far atom reverses a finite robust comparison -/

theorem exists_atom_second_moment_gt (ε K : ℝ) (hε : 0 < ε) : ∃ a : ℝ, ε * a ^ 2 > K := by
  let a : ℝ := max 1 ((K + 1) / ε)
  refine ⟨a, ?_⟩
  have ha1 : 1 ≤ a := le_max_left _ _
  have haK : (K + 1) / ε ≤ a := le_max_right _ _
  have hlin : K + 1 ≤ ε * a := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp haK
  have hsq : a ≤ a ^ 2 := by nlinarith
  have hmul : ε * a ≤ ε * a ^ 2 := mul_le_mul_of_nonneg_left hsq hε.le
  linarith

theorem mixture_variance_lower
    (ε m a s2 : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hs2 : 0 ≤ s2) :
    ε * a ^ 2 - ((1 - ε) * m + ε * a) ^ 2 ≤
      (1 - ε) * s2 + ε * a ^ 2 - ((1 - ε) * m + ε * a) ^ 2 := by
  have hnonneg : 0 ≤ (1 - ε) * s2 := mul_nonneg (sub_nonneg.mpr hε1) hs2
  linarith

/-- Variance of a mixture that equals `Z₀` with probability `1 - ε` and `a` with probability `ε`.
`v` is `Var(Z₀)` and `μ` is `E[Z₀]`, so `E[Z₀²] = v + μ²`. -/
theorem mixture_variance_identity (ε μ a v : ℝ) :
    (1 - ε) * (v + μ ^ 2) + ε * a ^ 2 - ((1 - ε) * μ + ε * a) ^ 2
      = (1 - ε) * v + ε * (1 - ε) * (a - μ) ^ 2 := by
  ring

theorem mixture_variance_unbounded (ε μ K : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ a : ℝ, ε * (1 - ε) * (a - μ) ^ 2 > K := by
  have hpos : 0 < ε * (1 - ε) := by nlinarith
  obtain ⟨b, hb⟩ := exists_atom_second_moment_gt (ε * (1 - ε)) K hpos
  refine ⟨b + μ, ?_⟩
  simpa [add_sub_cancel_right] using hb

/-- On the menu `\{0\}, \{1\}`, Bernoulli variances of the endpoint laws and of their midpoint. -/
theorem two_point_var (ε : ℝ) : ε * (1 - ε) = ε - ε ^ 2 := by ring

theorem two_point_endpoint_gap (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ε * (1 - ε) > 0 := by nlinarith

theorem two_point_fair : ((1 : ℝ) / 2) * (1 - 1 / 2) = 1 / 4 := by ring

theorem two_point_mid_gap (ε : ℝ) :
    ε * (1 - ε) - ((1 : ℝ) / 2) * (1 - 1 / 2) = ε * (1 - ε) - 1 / 4 := by ring

/-- The average of the product laws `(ε, 0)` and `(ε, 1)` is the product law `(ε, 1/2)`. -/
theorem two_point_midpoint (ε : ℝ) :
    ((ε + ε) / 2 = ε) ∧ ((0 + 1 : ℝ) / 2 = 1 / 2) := by
  constructor <;> ring

/-- The four cell terms comparing `(ε, 1/2)` with `(0, 1/2)` sum to `ε`.
This is coordinate arithmetic, not a distance between probability laws. -/
theorem two_point_hull_distance (ε : ℝ) (hε : 0 ≤ ε) :
    max ((1 - ε) / 2 - 1 / 2) 0 + max ((1 - ε) / 2 - 1 / 2) 0
      + max (ε / 2) 0 + max (ε / 2) 0 = ε := by
  have hshift : (1 - ε) / 2 - 1 / 2 = -ε / 2 := by ring
  rw [hshift]
  have hneg : -ε / 2 ≤ 0 := by linarith
  have hpos : 0 ≤ ε / 2 := by linarith
  simp [max_eq_right hneg, max_eq_left hpos]

/-- The scalar inequality `η(1-η) - (1-η^2)/4 < 0` for `0 ≤ η < 1/3`.
The identification of this expression with a contaminated variance is not proved here. -/
theorem two_point_contamination_gap (η : ℝ) (hη : 0 ≤ η) (hη1 : η < 1 / 3) :
    η * (1 - η) - (1 - η ^ 2) / 4 < 0 := by
  nlinarith

/-! ### Likelihood ratio and hazard rate on a finite ordered support -/

theorem lr_sign_integral
    {f r : ℝ → ℝ} (c t : ℝ) (ht : t ≤ c)
    (hf : ∀ x, 0 ≤ f x) (hr : ∀ x, x ≤ c → r x ≤ 1)
    (hf_int : IntegrableOn f (Iic t) volume)
    (hr_int : IntegrableOn (fun x => r x * f x) (Iic t) volume) :
    ∫ x in Iic t, r x * f x ∂volume ≤ ∫ x in Iic t, f x ∂volume := by
  apply setIntegral_mono_on hr_int hf_int measurableSet_Iic
  intro x hx
  have hrx : r x ≤ 1 := hr x (le_trans (mem_Iic.mp hx) ht)
  nlinarith [hf x, hrx]

theorem hazard_survival_step (p s : ℝ) (hs : 0 < s) :
    s - p = s * (1 - p / s) := by
  field_simp

/-! ### Sion's theorem on a finite sample space -/

variable {ι : Type*} [Fintype ι]

/-- Tests with values in `[0,1]`. -/
def testBox : Set (ι → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) 1

lemma testBox_convex : Convex ℝ (testBox : Set (ι → ℝ)) :=
  convex_pi fun _ _ => convex_Icc 0 1

lemma testBox_compact : IsCompact (testBox : Set (ι → ℝ)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma testBox_nonempty : (testBox : Set (ι → ℝ)).Nonempty :=
  ⟨fun _ => 0, by intro _ _; simp⟩

noncomputable def gap (p φ μ : ι → ℝ) : ℝ := ∑ i, φ i * (p i - μ i)

lemma continuous_gap_left (p μ : ι → ℝ) : Continuous fun φ : ι → ℝ => gap p φ μ := by
  unfold gap
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

lemma continuous_gap_right (p φ : ι → ℝ) : Continuous fun μ : ι → ℝ => gap p φ μ := by
  unfold gap
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_const.sub (continuous_apply i)))

lemma gap_affine_left (p μ φ ψ : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    gap p (a • φ + b • ψ) μ = a * gap p φ μ + b * gap p ψ μ := by
  unfold gap
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i, (a * φ i + b * ψ i) * (p i - μ i) =
      a * (φ i * (p i - μ i)) + b * (ψ i * (p i - μ i)) := fun i => by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]

lemma gap_affine_right (p φ μ ν : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    gap p φ (a • μ + b • ν) = a * gap p φ μ + b * gap p φ ν := by
  unfold gap
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i, φ i * (p i - (a * μ i + b * ν i)) =
      a * (φ i * (p i - μ i)) + b * (φ i * (p i - ν i)) := by
    intro i
    calc
      φ i * (p i - (a * μ i + b * ν i))
          = φ i * ((a + b) * p i - (a * μ i + b * ν i)) := by rw [hab, one_mul]
      _ = a * (φ i * (p i - μ i)) + b * (φ i * (p i - ν i)) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]

lemma convexOn_gap_left (p μ : ι → ℝ) {s : Set (ι → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun φ => gap p φ μ) := by
  refine ⟨hs, ?_⟩
  intro φ _ ψ _ a b _ _ hab
  have h := gap_affine_left p μ φ ψ hab
  simp only [smul_eq_mul] at h ⊢
  exact le_of_eq h

lemma concaveOn_gap_left (p μ : ι → ℝ) {s : Set (ι → ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun φ => gap p φ μ) := by
  refine ⟨hs, ?_⟩
  intro φ _ ψ _ a b _ _ hab
  have h := gap_affine_left p μ φ ψ hab
  simp only [smul_eq_mul] at h ⊢
  exact le_of_eq h.symm

lemma concaveOn_negGap_right (p φ : ι → ℝ) {s : Set (ι → ℝ)} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun μ => -gap p φ μ) := by
  refine ⟨hs, ?_⟩
  intro μ _ ν _ a b _ _ hab
  have h := gap_affine_right p φ μ ν hab
  simp only [smul_eq_mul, Pi.neg_apply] at h ⊢
  linarith

/-- Sion's saddle-point theorem applies to the test/mixture payoff on a finite
sample space. The test set is the compact convex box `[0,1]^ι`. A set of
mixtures is an arbitrary nonempty compact convex set. The resulting test has
gap at least as large against every mixture as every other test has against
the saddle mixture. -/
theorem finite_sion_saddle (p : ι → ℝ) {Y : Set (ι → ℝ)}
    (hYne : Y.Nonempty) (hYconv : Convex ℝ Y) (hYcomp : IsCompact Y) :
    ∃ φ ∈ testBox, ∃ μ ∈ Y, ∀ φ' ∈ testBox, ∀ μ' ∈ Y,
      gap p φ' μ ≤ gap p φ μ' := by
  let f : (ι → ℝ) → (ι → ℝ) → ℝ := fun φ μ => -gap p φ μ
  have hfy : ∀ μ ∈ Y, LowerSemicontinuousOn (fun φ => f φ μ) testBox := by
    intro μ _
    exact ((continuous_gap_left p μ).neg.continuousOn).lowerSemicontinuousOn
  have hfy' : ∀ μ ∈ Y, QuasiconvexOn ℝ testBox fun φ => f φ μ := by
    intro μ _
    exact ((concaveOn_gap_left p μ testBox_convex).neg).quasiconvexOn
  have hfx : ∀ φ ∈ testBox, UpperSemicontinuousOn (fun μ => f φ μ) Y := by
    intro φ _
    exact (continuous_gap_right p φ).neg.continuousOn.upperSemicontinuousOn
  have hfx' : ∀ φ ∈ testBox, QuasiconcaveOn ℝ Y fun μ => f φ μ := by
    intro φ _
    exact (concaveOn_negGap_right p φ hYconv).quasiconcaveOn
  obtain ⟨φ, hφ, μ, hμ, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn (f := f) testBox_nonempty testBox_convex testBox_compact
      hfy hfy' hYconv hYne hYcomp hfx hfx'
  refine ⟨φ, hφ, μ, hμ, ?_⟩
  intro φ' hφ' μ' hμ'
  linarith [hsaddle φ' hφ' μ' hμ']

lemma gap_le_posPart (p φ μ : ι → ℝ) (hφ : φ ∈ testBox) :
    gap p φ μ ≤ ∑ i, max (p i - μ i) 0 := by
  unfold gap
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 0 ≤ φ i ∧ φ i ≤ 1 := by
    have : φ i ∈ Icc (0 : ℝ) 1 := hφ i trivial
    simpa using this
  rcases hi with ⟨h0, h1⟩
  by_cases h : p i - μ i ≤ 0
  · have hmul : φ i * (p i - μ i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 h
    simpa [max_eq_right h] using hmul
  · push_neg at h
    have hmul : φ i * (p i - μ i) ≤ p i - μ i := by
      nlinarith
    simpa [max_eq_left (le_of_lt h)] using hmul

lemma exists_gap_eq_posPart (p μ : ι → ℝ) :
    ∃ φ ∈ testBox, gap p φ μ = ∑ i, max (p i - μ i) 0 := by
  refine ⟨fun i => if μ i < p i then 1 else 0, ?_, ?_⟩
  · intro i _
    by_cases h : μ i < p i <;> simp [h, testBox]
  · unfold gap
    refine Finset.sum_congr rfl fun i _ => ?_
    show (if μ i < p i then (1 : ℝ) else 0) * (p i - μ i) = max (p i - μ i) 0
    by_cases h : μ i < p i
    · rw [if_pos h, max_eq_left (show (0 : ℝ) ≤ p i - μ i by linarith)]
      ring
    · have hle : p i - μ i ≤ 0 := by linarith
      rw [if_neg h, max_eq_right hle]
      ring

/-- If `p` lies outside a nonempty compact convex set of mixtures, Sion's theorem
supplies a `[0,1]`-valued test whose gap against every mixture is at least the
positive-part gap against the saddle mixture. -/
theorem finite_sion_test (p : ι → ℝ) {Y : Set (ι → ℝ)}
    (hYne : Y.Nonempty) (hYconv : Convex ℝ Y) (hYcomp : IsCompact Y) (hp : p ∉ Y) :
    ∃ φ ∈ testBox, ∃ μ ∈ Y, p ≠ μ ∧ ∀ μ' ∈ Y,
      ∑ i, max (p i - μ i) 0 ≤ gap p φ μ' := by
  obtain ⟨φ, hφ, μ, hμ, hsaddle⟩ := finite_sion_saddle p hYne hYconv hYcomp
  obtain ⟨ψ, hψ, hψeq⟩ := exists_gap_eq_posPart p μ
  refine ⟨φ, hφ, μ, hμ, ?_, ?_⟩
  · intro hpm
    exact hp (hpm ▸ hμ)
  · intro μ' hμ'
    have hmax : gap p ψ μ ≤ gap p φ μ := hsaddle ψ hψ μ hμ
    have hlower : gap p φ μ ≤ gap p φ μ' := hsaddle φ hφ μ' hμ'
    linarith [hψeq]

/-! ### The product-law constant κ(δ)

The minimization in Theorem 10. `tvBernoulli` is total variation in the
paper's convention: the sum of the positive cell differences. -/

noncomputable section

def tvBernoulli (p q u v : ℝ) : ℝ :=
  max ((1 - p) * (1 - q) - (1 - u) * (1 - v)) 0 +
  max ((1 - p) * q - (1 - u) * v) 0 +
  max (p * (1 - q) - u * (1 - v)) 0 +
  max (p * q - u * v) 0

/-- `1 - √(1 - δ)` for `δ ≤ 3/4`, and `δ - 1/4` otherwise. -/
def kappa (δ : ℝ) : ℝ :=
  if δ ≤ (3 : ℝ) / 4 then 1 - Real.sqrt (1 - δ) else δ - 1 / 4

theorem kappa_at_three_quarters :
    kappa ((3 : ℝ) / 4) = 1 / 2 ∧ (3 : ℝ) / 4 - 1 / 4 = 1 / 2 := by
  constructor
  · unfold kappa
    simp only [le_refl, ↓reduceIte]
    have hsqrt : Real.sqrt (1 - (3 : ℝ) / 4) = 1 / 2 := by
      have : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by norm_num)]
    linarith
  · ring

theorem cell_mass_lower {p q : ℝ} (hp : 0 ≤ p) (hq1 : q ≤ 1) :
    q - p ≤ (1 - p) * q := by
  nlinarith

theorem margin_product_bound {p q δ : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hδ : p + δ ≤ q) :
    δ ≤ (1 - p) * q := by
  have : q - p ≤ (1 - p) * q := cell_mass_lower hp hq
  linarith

theorem null_cell_quarter {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (huv : v ≤ u) : (1 - u) * v ≤ 1 / 4 := by
  have h1 : (1 - u) * v ≤ (1 - v) * v := by nlinarith
  have h2 : (1 - v) * v ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  linarith

theorem mul_le_posPart {φ d : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) : φ * d ≤ max d 0 := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd]
    nlinarith
  · rw [max_eq_right (le_of_not_ge hd)]
    nlinarith

theorem expectation_le_tv {φ00 φ01 φ10 φ11 p q u v : ℝ}
    (h00 : 0 ≤ φ00) (h00' : φ00 ≤ 1) (h01 : 0 ≤ φ01) (h01' : φ01 ≤ 1)
    (h10 : 0 ≤ φ10) (h10' : φ10 ≤ 1) (h11 : 0 ≤ φ11) (h11' : φ11 ≤ 1) :
    φ00 * ((1 - p) * (1 - q) - (1 - u) * (1 - v)) +
        φ01 * ((1 - p) * q - (1 - u) * v) +
        φ10 * (p * (1 - q) - u * (1 - v)) +
        φ11 * (p * q - u * v) ≤
      tvBernoulli p q u v := by
  unfold tvBernoulli
  have h00d := mul_le_posPart (d := (1 - p) * (1 - q) - (1 - u) * (1 - v)) h00 h00'
  have h01d := mul_le_posPart (d := (1 - p) * q - (1 - u) * v) h01 h01'
  have h10d := mul_le_posPart (d := p * (1 - q) - u * (1 - v)) h10 h10'
  have h11d := mul_le_posPart (d := p * q - u * v) h11 h11'
  linarith

theorem cell10_square {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) :
    (1 - q) ^ 2 ≤ (1 - p) * (1 - q) := by
  nlinarith

theorem sqrt_ge_of_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t ^ 2 ≤ s ^ 2) : t ≤ s := by
  have := sq_le_sq.mp h
  simpa [abs_of_nonneg hs, abs_of_nonneg ht] using this

theorem cell10_root {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) :
    1 - q ≤ Real.sqrt ((1 - p) * (1 - q)) := by
  have hnn : 0 ≤ (1 - p) * (1 - q) := by nlinarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hs : 0 ≤ Real.sqrt ((1 - p) * (1 - q)) := Real.sqrt_nonneg _
  apply sqrt_ge_of_sq hs h1q
  rw [Real.sq_sqrt hnn]
  exact cell10_square hpq hq

theorem sqrt_am_gm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have hnn : 0 ≤ a * b := mul_nonneg ha hb
  have hsum : 0 ≤ (a + b) / 2 := by nlinarith
  apply sqrt_ge_of_sq hsum (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hnn]
  nlinarith [sq_nonneg (a - b)]

theorem sq_difference (R : ℝ) :
    ((1 - R ^ 2) ^ 2 + 1) - (R ^ 2 - 2 * R + 2) ^ 2
      = 2 * (R - 1) ^ 2 * (2 * R - 1) := by ring

theorem quad_chord (δ p p1 p2 : ℝ) :
    (p2 - p1) * ((1 - p) * (p + δ)) - (p2 - p) * ((1 - p1) * (p1 + δ)) -
        (p - p1) * ((1 - p2) * (p2 + δ))
      = (p - p1) * (p2 - p) * (p2 - p1) := by ring

theorem quad_min_endpoint {δ p p1 p2 : ℝ} (h1 : p1 ≤ p) (h2 : p ≤ p2) :
    min ((1 - p1) * (p1 + δ)) ((1 - p2) * (p2 + δ)) ≤ (1 - p) * (p + δ) := by
  set f : ℝ → ℝ := fun t => (1 - t) * (t + δ)
  have hchord : (p2 - p1) * f p = (p2 - p) * f p1 + (p - p1) * f p2 +
      (p - p1) * (p2 - p) * (p2 - p1) := by
    have := quad_chord δ p p1 p2
    linarith
  by_cases hlt : p1 < p2
  · have hc : 0 < p2 - p1 := sub_pos.mpr hlt
    have hextra : 0 ≤ (p - p1) * (p2 - p) * (p2 - p1) := by
      have ha : 0 ≤ p - p1 := sub_nonneg.mpr h1
      have hb : 0 ≤ p2 - p := sub_nonneg.mpr h2
      have hc0 : 0 ≤ p2 - p1 := le_of_lt hc
      exact mul_nonneg (mul_nonneg ha hb) hc0
    have hmin1 : min (f p1) (f p2) ≤ f p1 := min_le_left _ _
    have hmin2 : min (f p1) (f p2) ≤ f p2 := min_le_right _ _
    have hmul : (p2 - p1) * min (f p1) (f p2) ≤ (p2 - p1) * f p := by
      nlinarith [hchord, hextra, hmin1, hmin2]
    exact le_of_mul_le_mul_left hmul hc
  · have heq : p1 = p2 := le_antisymm (le_trans h1 h2) (not_lt.mp hlt)
    have hp : p = p1 := le_antisymm (heq ▸ h2) h1
    simp [f, hp, heq, min_eq_left le_rfl]

theorem margin_h_bound {δ a : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha0 : δ ≤ a) (ha1 : a ≤ 1) :
    1 - Real.sqrt (1 - δ) ≤ a - Real.sqrt (a * (a - δ)) := by
  set S := Real.sqrt (1 - δ)
  have hSsq : S ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have ht0 : 0 ≤ a - 1 + S := by
    have hbase : (1 - a) ^ 2 ≤ 1 - δ := by nlinarith
    have : 1 - a ≤ S := sqrt_ge_of_sq hS0 (by linarith) (by
      rw [hSsq]
      nlinarith)
    linarith
  set t := a - 1 + S
  have hdiff : a * (a - δ) ≤ t ^ 2 := by
    have : t ^ 2 - a * (a - δ) = (1 - a) * (1 - S) ^ 2 := by
      simp only [t]
      nlinarith [hSsq]
    nlinarith [sq_nonneg (1 - S)]
  have harg : 0 ≤ a * (a - δ) := by nlinarith
  have hsqrt : Real.sqrt (a * (a - δ)) ≤ t := by
    have : Real.sqrt (a * (a - δ)) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hdiff
    rwa [Real.sqrt_sq ht0] at this
  linarith

theorem first_case_empty {p q δ : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hδ : (3 : ℝ) / 4 < δ)
    (hmargin : p + δ ≤ q) : (1 - p) * (1 - q) < 1 / 4 := by
  have : (1 - p) * (1 - q) ≤ 1 - δ := by nlinarith
  linarith

theorem second_case_empty {p q δ : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hδ : (3 : ℝ) / 4 < δ)
    (hmargin : p + δ ≤ q) : p * q < 1 / 4 := by
  have hp' : p ≤ 1 - δ := by linarith
  have : p * q ≤ 1 - δ := by nlinarith
  linarith

theorem endpoint_root (δ : ℝ) :
    let a := (δ + Real.sqrt (δ ^ 2 + 1)) / 2
    a * (a - δ) = 1 / 4 := by
  intro a
  have hs : 0 ≤ δ ^ 2 + 1 := by nlinarith
  have hsq : Real.sqrt (δ ^ 2 + 1) ^ 2 = δ ^ 2 + 1 := Real.sq_sqrt hs
  simp only [a]
  nlinarith [hsq]

theorem endpoint_ge_kappa {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (3 : ℝ) / 4) :
    1 - Real.sqrt (1 - δ) ≤
      (δ + Real.sqrt (δ ^ 2 + 1)) / 2 - 1 / 2 := by
  set R := Real.sqrt (1 - δ)
  have hRsq : R ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRhalf : 1 / 2 ≤ R := by
    have hle : (1 / 2) ^ 2 ≤ 1 - δ := by nlinarith
    have : 1 / 2 ≤ Real.sqrt (1 - δ) := sqrt_ge_of_sq (Real.sqrt_nonneg _) (by norm_num) (by
      rw [Real.sq_sqrt (by linarith)]
      nlinarith)
    simpa [R] using this
  have hpos : 0 ≤ R ^ 2 - 2 * R + 2 := by nlinarith [sq_nonneg (R - 1)]
  have hsqdiff : 0 ≤ Real.sqrt (δ ^ 2 + 1) ^ 2 - (R ^ 2 - 2 * R + 2) ^ 2 := by
    have hsqrt : Real.sqrt (δ ^ 2 + 1) ^ 2 = (1 - R ^ 2) ^ 2 + 1 := by
      rw [Real.sq_sqrt (by nlinarith)]
      nlinarith [hRsq]
    rw [hsqrt]
    have := sq_difference R
    nlinarith [sq_nonneg (R - 1), hRhalf]
  have hlin : 0 ≤ R ^ 2 - 2 * R + 2 := hpos
  have hsqrtpos : 0 ≤ Real.sqrt (δ ^ 2 + 1) := Real.sqrt_nonneg _
  have hcmp : R ^ 2 - 2 * R + 2 ≤ Real.sqrt (δ ^ 2 + 1) :=
    sqrt_ge_of_sq hsqrtpos hlin (by nlinarith [hsqdiff])
  have heq : 3 - 2 * R - δ = R ^ 2 - 2 * R + 2 := by nlinarith [hRsq]
  linarith [hcmp, heq]

theorem tv_reflect (p q u v : ℝ) :
    tvBernoulli (1 - q) (1 - p) (1 - v) (1 - u) = tvBernoulli p q u v := by
  unfold tvBernoulli
  have h00 : (1 - (1 - q)) * (1 - (1 - p)) - (1 - (1 - v)) * (1 - (1 - u)) =
      p * q - u * v := by ring
  have h01 : (1 - (1 - q)) * (1 - p) - (1 - (1 - v)) * (1 - u) =
      (1 - p) * q - (1 - u) * v := by ring
  have h10 : (1 - q) * (1 - (1 - p)) - (1 - v) * (1 - (1 - u)) =
      p * (1 - q) - u * (1 - v) := by ring
  have h11 : (1 - q) * (1 - p) - (1 - v) * (1 - u) =
      (1 - p) * (1 - q) - (1 - u) * (1 - v) := by ring
  rw [h00, h01, h10, h11]
  ac_rfl

/-- The agreeing-cell case `(1-p)(1-q) ≥ 1/4` of the product-law bound. -/
theorem tv_ge_kappa_of_agreeing {δ p q u v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hmargin : p + δ ≤ q)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ≤ u)
    (_hagree : 1 / 4 ≤ (1 - p) * (1 - q)) :
    1 - Real.sqrt (1 - δ) ≤ tvBernoulli p q u v := by
  set s := Real.sqrt ((1 - p) * (1 - q))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs12 : 1 / 2 ≤ s := by
    have : (1 / 2) ^ 2 ≤ (1 - p) * (1 - q) := by nlinarith
    exact sqrt_ge_of_sq hs0 (by norm_num) (by
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ (1 - p) * (1 - q))]
      nlinarith)
  have hs1 : s ≤ 1 := by
    have : (1 - p) * (1 - q) ≤ 1 := by nlinarith
    have : s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
    simpa using this
  set c := 1 - 1 / (2 * s)
  have hc0 : 0 ≤ c := by
    have : 1 / (2 * s) ≤ 1 := by
      have hspos : 0 < s := by linarith
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * s)]
      linarith
    linarith
  have hc1 : c ≤ 1 := by
    have : 0 ≤ 1 / (2 * s) := by positivity
    linarith
  have hquad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x - (1 - c) * x ^ 2 ≤ s / 2 := by
    intro x hx0 hx1
    have hb : 1 - c = 1 / (2 * s) := by simp [c]
    have hmax : x - (1 / (2 * s)) * x ^ 2 ≤ s / 2 := by
      have hspos : 0 < s := by linarith
      have : s / 2 - (x - (1 / (2 * s)) * x ^ 2) =
          (1 / (2 * s)) * (x - s) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (x - s)]
    simpa [hb] using hmax
  have hy : v ≤ 1 - (1 - u) := by linarith
  have hEQ : (1 - u) * (c + (1 - c) * v) ≤ s / 2 := by
    have hvx : v ≤ u := by linarith
    have hcmp : c + (1 - c) * v ≤ c + (1 - c) * u := by
      nlinarith [hvx, hc1]
    have hmul : (1 - u) * (c + (1 - c) * v) ≤ (1 - u) * (c + (1 - c) * u) :=
      mul_le_mul_of_nonneg_left hcmp (by linarith [hu1])
    have hid : (1 - u) * (c + (1 - c) * u) = (1 - u) - (1 - c) * (1 - u) ^ 2 := by
      ring
    have := hquad (1 - u) (by linarith) (by linarith)
    linarith
  have hEP : (1 - p) * (1 - q) * c + (1 - p) * q = (1 - p) - s / 2 := by
    have hs2 : s ^ 2 = (1 - p) * (1 - q) := Real.sq_sqrt (by nlinarith)
    have hspos : s ≠ 0 := by linarith
    have hcancel : s ^ 2 * (1 / (2 * s)) = s / 2 := by
      field_simp [hspos]
    calc
      (1 - p) * (1 - q) * c + (1 - p) * q
          = s ^ 2 * (1 - 1 / (2 * s)) + (1 - p) * q := by rw [hs2]
      _ = s ^ 2 - s ^ 2 * (1 / (2 * s)) + (1 - p) * q := by ring
      _ = s ^ 2 - s / 2 + (1 - p) * q := by rw [hcancel]
      _ = (1 - p) * (1 - q) - s / 2 + (1 - p) * q := by rw [hs2]
      _ = (1 - p) - s / 2 := by ring
  have hgap : (1 - p) - s ≤
      (1 - p) * (1 - q) * c + (1 - p) * q -
        ((1 - u) * (1 - v) * c + (1 - u) * v) := by
    have hnullform : (1 - u) * (1 - v) * c + (1 - u) * v =
        (1 - u) * (c + (1 - c) * v) := by ring
    linarith [hEP, hEQ, hnullform]
  have htest : (1 - p) * (1 - q) * c + (1 - p) * q -
      ((1 - u) * (1 - v) * c + (1 - u) * v) ≤ tvBernoulli p q u v := by
    have := expectation_le_tv (φ00 := c) (φ01 := 1) (φ10 := 0) (φ11 := 0)
      (p := p) (q := q) (u := u) (v := v) hc0 hc1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hrewrite :
        c * ((1 - p) * (1 - q) - (1 - u) * (1 - v)) +
            1 * ((1 - p) * q - (1 - u) * v) +
            0 * (p * (1 - q) - u * (1 - v)) +
            0 * (p * q - u * v)
          = (1 - p) * (1 - q) * c + (1 - p) * q -
            ((1 - u) * (1 - v) * c + (1 - u) * v) := by ring
    linarith [this, hrewrite]
  have ha : δ ≤ 1 - p := by linarith
  have ha1 : 1 - p ≤ 1 := by linarith
  have hprod : (1 - p) * (1 - q) ≤ (1 - p) * ((1 - p) - δ) := by nlinarith
  have hs_le : s ≤ Real.sqrt ((1 - p) * ((1 - p) - δ)) := Real.sqrt_le_sqrt hprod
  have hh := margin_h_bound (δ := δ) (a := 1 - p) (by linarith) hδ1 ha ha1
  have hdist : (1 - p) - s ≤ tvBernoulli p q u v := by
    linarith [hgap, htest]
  have hroot : 1 - Real.sqrt (1 - δ) ≤ (1 - p) - s := by
    linarith [hh, hs_le]
  linarith [hdist, hroot]

theorem tv_ge_kappa {δ p q u v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hmargin : p + δ ≤ q) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ≤ u) :
    kappa δ ≤ tvBernoulli p q u v := by
  have hmass : δ ≤ (1 - p) * q := margin_product_bound hp0 hq1 hmargin
  have hnull : (1 - u) * v ≤ 1 / 4 := null_cell_quarter hu0 hu1 hv0 hv1 huv
  have hind : (1 - p) * q - 1 / 4 ≤ tvBernoulli p q u v := by
    have := expectation_le_tv (φ00 := 0) (φ01 := 1) (φ10 := 0) (φ11 := 0)
      (p := p) (q := q) (u := u) (v := v)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [zero_mul, one_mul, add_zero, zero_add] at this
    linarith
  by_cases hbig : (3 : ℝ) / 4 ≤ δ
  · have hkappa : kappa δ ≤ δ - 1 / 4 := by
      unfold kappa
      split_ifs with hle
      · have hδ : δ = 3 / 4 := le_antisymm hle hbig
        rw [hδ]
        have hsqrt : Real.sqrt (1 - 3 / 4) = 1 / 2 := by
          have : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by ring
          rw [this, Real.sqrt_sq (by norm_num)]
        linarith
      · exact le_rfl
    linarith
  · push_neg at hbig
    have hkappa : kappa δ = 1 - Real.sqrt (1 - δ) := by
      unfold kappa
      rw [if_pos hbig.le]
    rw [hkappa]
    by_cases h1 : 1 / 4 ≤ (1 - p) * (1 - q)
    · exact tv_ge_kappa_of_agreeing hδ0 hδ1 hp0 hp1 hq0 hq1 hmargin hu0 hu1 hv0 hv1
        huv h1
    · by_cases h2 : 1 / 4 ≤ p * q
      · have hrev : 1 - Real.sqrt (1 - δ) ≤
            tvBernoulli (1 - q) (1 - p) (1 - v) (1 - u) :=
          tv_ge_kappa_of_agreeing hδ0 hδ1
            (show 0 ≤ 1 - q by linarith) (show 1 - q ≤ 1 by linarith)
            (show 0 ≤ 1 - p by linarith) (show 1 - p ≤ 1 by linarith)
            (show 1 - q + δ ≤ 1 - p by linarith)
            (show 0 ≤ 1 - v by linarith) (show 1 - v ≤ 1 by linarith)
            (show 0 ≤ 1 - u by linarith) (show 1 - u ≤ 1 by linarith)
            (show 1 - u ≤ 1 - v by linarith)
            (show 1 / 4 ≤ (1 - (1 - q)) * (1 - (1 - p)) by
              have : (1 - (1 - q)) * (1 - (1 - p)) = p * q := by ring
              linarith)
        linarith [hrev, tv_reflect p q u v]
      · have hthird : 1 - Real.sqrt (1 - δ) ≤ (1 - p) * q - 1 / 4 := by
          set a0 := (δ + Real.sqrt (δ ^ 2 + 1)) / 2
          have ha0prod : a0 * (a0 - δ) = 1 / 4 := endpoint_root δ
          have ha0ge : 1 / 2 ≤ a0 := by
            have : 1 ≤ Real.sqrt (δ ^ 2 + 1) := by
              have : (1 : ℝ) ^ 2 ≤ δ ^ 2 + 1 := by nlinarith
              exact sqrt_ge_of_sq (Real.sqrt_nonneg _) (by norm_num) (by
                rw [Real.sq_sqrt (by nlinarith)]
                nlinarith)
            simp only [a0]
            linarith [hδ0]
          have hleft : 1 - Real.sqrt (1 - δ) ≤ a0 - 1 / 2 := by
            have := endpoint_ge_kappa (δ := δ) (by linarith) hbig.le
            simpa [a0] using this
          have ha : 0 < 1 - p := by
            have : p < 1 := by
              by_contra h
              push_neg at h
              have : p = 1 := le_antisymm hp1 h
              linarith
            linarith
          by_cases hpleft : a0 ≤ 1 - p
          · have hqmin : 1 - (1 / 4) / (1 - p) ≤ q := by
              have hle : (1 - p) * (1 - q) ≤ 1 / 4 := by linarith
              have : 1 - q ≤ (1 / 4) / (1 - p) :=
                (le_div_iff₀ ha).mpr (by nlinarith [hle])
              linarith
            have hgap : a0 - 1 / 2 ≤ (1 - p) - 1 / 2 := by linarith
            have hcell : (1 - p) - 1 / 2 ≤ (1 - p) * q - 1 / 4 := by
              have hid : (1 - p) * (1 - (1 / 4) / (1 - p)) = (1 - p) - 1 / 4 := by
                field_simp [ha.ne']
              nlinarith [hqmin, ha, hid]
            linarith
          · push_neg at hpleft
            have hpge : 1 - a0 ≤ p := by linarith
            set pr := (-δ + Real.sqrt (δ ^ 2 + 1)) / 2
            have hprprod : pr * (pr + δ) = 1 / 4 := by
              have hs : Real.sqrt (δ ^ 2 + 1) ^ 2 = δ ^ 2 + 1 := Real.sq_sqrt (by nlinarith)
              simp only [pr]
              field_simp
              nlinarith [hs]
            have hprge : p ≤ pr := by
              by_contra hgt
              have hlt : pr < p := lt_of_not_ge hgt
              have hdiff : p * (p + δ) - pr * (pr + δ) = (p - pr) * (p + pr + δ) := by ring
              have hpr0 : 0 ≤ pr := by
                simp only [pr]
                have hsqrt : δ ≤ Real.sqrt (δ ^ 2 + 1) := by
                  exact sqrt_ge_of_sq (Real.sqrt_nonneg _) (by linarith) (by
                    rw [Real.sq_sqrt (by nlinarith)]
                    nlinarith)
                linarith
              have hposdiff : 0 < p * (p + δ) - pr * (pr + δ) := by
                have : 0 < (p - pr) * (p + pr + δ) :=
                  mul_pos (sub_pos.mpr hlt) (by linarith [hp0, hδ0, hpr0])
                linarith [hdiff]
              have hpδ : p * (p + δ) ≤ p * q := by nlinarith [hmargin, hp0]
              have hltq : p * q < 1 / 4 := lt_of_not_ge h2
              linarith [hprprod]
            have hf : min ((1 - (1 - a0)) * ((1 - a0) + δ)) ((1 - pr) * (pr + δ)) ≤
                (1 - p) * (p + δ) := quad_min_endpoint hpge hprge
            set A := (1 - (1 - a0)) * ((1 - a0) + δ)
            set B := (1 - pr) * (pr + δ)
            have hleftv : A - 1 / 4 = a0 - 1 / 2 := by
              calc A - 1 / 4
                  = a0 * (1 - (a0 - δ)) - a0 * (a0 - δ) := by
                    rw [ha0prod]; ring
                _ = a0 - 2 * (a0 * (a0 - δ)) := by ring
                _ = a0 - 2 * (1 / 4) := by rw [ha0prod]
                _ = a0 - 1 / 2 := by ring
            have hrightv : B - 1 / 4 = (pr + δ) - 1 / 2 := by
              calc B - 1 / 4
                  = (1 - pr) * (pr + δ) - pr * (pr + δ) := by rw [hprprod]
                _ = (pr + δ) - 2 * (pr * (pr + δ)) := by ring
                _ = (pr + δ) - 2 * (1 / 4) := by rw [hprprod]
                _ = (pr + δ) - 1 / 2 := by ring
            have hshift : min A B - 1 / 4 = min (A - 1 / 4) (B - 1 / 4) := by
              have h := min_add_add_right (A - 1 / 4) (B - 1 / 4) (1 / 4)
              have hA : A - 1 / 4 + 1 / 4 = A := by ring
              have hB : B - 1 / 4 + 1 / 4 = B := by ring
              rw [hA, hB] at h
              rw [h]
              ring
            have ha0le : a0 ≤ 1 := by
              have hsqrt : Real.sqrt (δ ^ 2 + 1) ≤ 2 - δ := by
                have hpoly : (2 - δ) ^ 2 - (δ ^ 2 + 1) = 3 - 4 * δ := by ring
                have hnn : δ ^ 2 + 1 ≤ (2 - δ) ^ 2 := by linarith [hbig.le, hpoly]
                exact sqrt_ge_of_sq (by linarith) (Real.sqrt_nonneg _) (by
                  rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ) zero_le_one)]
                  exact hnn)
              simp only [a0]
              linarith
            have hprδ : pr + δ = a0 := by
              simp only [pr, a0]
              ring
            have hrightkappa : 1 - Real.sqrt (1 - δ) ≤ (pr + δ) - 1 / 2 := by
              have hs : Real.sqrt (pr * (pr + δ)) = 1 / 2 := by
                rw [hprprod]
                have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by ring
                rw [this, Real.sqrt_sq (by norm_num)]
              have hδle : δ ≤ pr + δ := by
                rw [hprδ]
                simp only [a0]
                have : δ ≤ Real.sqrt (δ ^ 2 + 1) :=
                  sqrt_ge_of_sq (Real.sqrt_nonneg _) (le_of_lt hδ0) (by
                    rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ) zero_le_one)]
                    exact le_add_of_nonneg_right zero_le_one)
                linarith
              have hbound := margin_h_bound (δ := δ) (a := pr + δ) (le_of_lt hδ0) hδ1
                hδle (by linarith [hprδ, ha0le])
              linarith [hs, hbound]
            have hcell : 1 - Real.sqrt (1 - δ) ≤ (1 - p) * (p + δ) - 1 / 4 := by
              have hAB : min A B ≤ (1 - p) * (p + δ) := hf
              have hmin : min (a0 - 1 / 2) ((pr + δ) - 1 / 2) ≤
                  (1 - p) * (p + δ) - 1 / 4 := by
                rw [← hleftv, ← hrightv, ← hshift]
                linarith
              exact le_trans (le_min (by linarith [hleft]) hrightkappa) hmin
            have hstep : (1 - p) * (p + δ) ≤ (1 - p) * q :=
              mul_le_mul_of_nonneg_left hmargin (by linarith)
            linarith [hcell, hstep]
        linarith [hind, hthird]

theorem kappa_corner_low {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ (3 : ℝ) / 4) :
    tvBernoulli 0 δ (1 - Real.sqrt (1 - δ)) (1 - Real.sqrt (1 - δ)) = kappa δ := by
  set s := Real.sqrt (1 - δ)
  have hs : s ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    have : s ≤ Real.sqrt 1 := by
      simp only [s]
      exact Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_one] at this
  have hkappa : kappa δ = 1 - s := by
    unfold kappa
    rw [if_pos hδ1]
  rw [hkappa]
  unfold tvBernoulli
  have h00 : (1 - (0 : ℝ)) * (1 - δ) - (1 - (1 - s)) * (1 - (1 - s)) = 0 := by
    calc
      (1 - (0 : ℝ)) * (1 - δ) - (1 - (1 - s)) * (1 - (1 - s)) = (1 - δ) - s ^ 2 := by ring
      _ = 0 := by rw [hs]; ring
  have h01 : (1 - (0 : ℝ)) * δ - (1 - (1 - s)) * (1 - s) = 1 - s := by
    calc
      (1 - (0 : ℝ)) * δ - (1 - (1 - s)) * (1 - s) = δ - s + s ^ 2 := by ring
      _ = 1 - s := by rw [hs]; ring
  have h10 : (0 : ℝ) * (1 - δ) - (1 - s) * (1 - (1 - s)) = -((1 - s) * s) := by ring
  have h11 : (0 : ℝ) * δ - (1 - s) * (1 - s) = -((1 - s) ^ 2) := by ring
  have h00le : (1 - (0 : ℝ)) * (1 - δ) - (1 - (1 - s)) * (1 - (1 - s)) ≤ 0 := by linarith
  have h01ge : 0 ≤ (1 - (0 : ℝ)) * δ - (1 - (1 - s)) * (1 - s) := by linarith [h01, hs1]
  have h10le : (0 : ℝ) * (1 - δ) - (1 - s) * (1 - (1 - s)) ≤ 0 := by
    rw [h10]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hs1]) hs0)
  have h11le : (0 : ℝ) * δ - (1 - s) * (1 - s) ≤ 0 := by
    rw [h11]
    exact neg_nonpos.mpr (sq_nonneg (1 - s))
  rw [max_eq_right h00le, max_eq_left h01ge, max_eq_right h10le, max_eq_right h11le, h01]
  ring

theorem kappa_corner_high {δ : ℝ} (hδ0 : (3 : ℝ) / 4 ≤ δ) (hδ1 : δ ≤ 1) :
    tvBernoulli 0 δ (1 / 2) (1 / 2) = kappa δ := by
  have hkappa : kappa δ = δ - 1 / 4 := by
    unfold kappa
    split_ifs with hle
    · have hδ : δ = 3 / 4 := le_antisymm hle hδ0
      rw [hδ]
      have : Real.sqrt (1 - 3 / 4) = 1 / 2 := by
        have : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by norm_num)]
      linarith
    · rfl
  rw [hkappa]
  unfold tvBernoulli
  have h00 : (1 - (0 : ℝ)) * (1 - δ) - (1 - 1 / 2) * (1 - 1 / 2) = 3 / 4 - δ := by ring
  have h01 : (1 - (0 : ℝ)) * δ - (1 - 1 / 2) * (1 / 2) = δ - 1 / 4 := by ring
  have h10 : (0 : ℝ) * (1 - δ) - (1 / 2) * (1 - 1 / 2) = -(1 / 4) := by ring
  have h11 : (0 : ℝ) * δ - (1 / 2) * (1 / 2) = -(1 / 4) := by ring
  rw [max_eq_right (show (1 - (0 : ℝ)) * (1 - δ) - (1 - 1 / 2) * (1 - 1 / 2) ≤ 0 by linarith),
    max_eq_left (show 0 ≤ (1 - (0 : ℝ)) * δ - (1 - 1 / 2) * (1 / 2) by linarith),
    max_eq_right (show (0 : ℝ) * (1 - δ) - (1 / 2) * (1 - 1 / 2) ≤ 0 by norm_num),
    max_eq_right (show (0 : ℝ) * δ - (1 / 2) * (1 / 2) ≤ 0 by norm_num), h01]
  ring

theorem kappa_corner_low_reflect {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ (3 : ℝ) / 4) :
    tvBernoulli (1 - δ) 1 (Real.sqrt (1 - δ)) (Real.sqrt (1 - δ)) = kappa δ := by
  have h := kappa_corner_low hδ0 hδ1
  have hsame := tv_reflect 0 δ (1 - Real.sqrt (1 - δ)) (1 - Real.sqrt (1 - δ))
  calc
    tvBernoulli (1 - δ) 1 (Real.sqrt (1 - δ)) (Real.sqrt (1 - δ))
        = tvBernoulli (1 - δ) (1 - 0) (1 - (1 - Real.sqrt (1 - δ)))
            (1 - (1 - Real.sqrt (1 - δ))) := by
          congr <;> ring
    _ = kappa δ := by linarith [hsame, h]

theorem kappa_corner_high_reflect {δ : ℝ} (hδ0 : (3 : ℝ) / 4 ≤ δ) (hδ1 : δ ≤ 1) :
    tvBernoulli (1 - δ) 1 (1 / 2) (1 / 2) = kappa δ := by
  have h := kappa_corner_high hδ0 hδ1
  have hsame := tv_reflect 0 δ (1 / 2) (1 / 2)
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  rw [h1] at hsame
  linarith

/-! ### Supremum over tests, the exact distance, and the packaged infimum -/

def testGap (φ00 φ01 φ10 φ11 p q u v : ℝ) : ℝ :=
  φ00 * ((1 - p) * (1 - q) - (1 - u) * (1 - v)) +
    φ01 * ((1 - p) * q - (1 - u) * v) +
    φ10 * (p * (1 - q) - u * (1 - v)) +
    φ11 * (p * q - u * v)

def bernoulliTests (p q u v : ℝ) : Set ℝ :=
  {g | ∃ φ00 φ01 φ10 φ11 : ℝ,
    0 ≤ φ00 ∧ φ00 ≤ 1 ∧ 0 ≤ φ01 ∧ φ01 ≤ 1 ∧ 0 ≤ φ10 ∧ φ10 ≤ 1 ∧ 0 ≤ φ11 ∧ φ11 ≤ 1 ∧
      g = testGap φ00 φ01 φ10 φ11 p q u v}

def posCoeff (d : ℝ) : ℝ := if 0 ≤ d then 1 else 0

theorem posCoeff_bounds (d : ℝ) : 0 ≤ posCoeff d ∧ posCoeff d ≤ 1 := by
  unfold posCoeff
  split_ifs <;> norm_num

theorem posCoeff_mul (d : ℝ) : posCoeff d * d = max d 0 := by
  unfold posCoeff
  split_ifs with h
  · simp [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h)]

theorem abs_max0_sub (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [max_eq_left hx, max_eq_left hy]
  · simp only [max_eq_left hx, max_eq_right (le_of_not_ge hy), sub_zero, abs_of_nonneg hx]
    have hxy : 0 ≤ x - y := by linarith
    rw [abs_of_nonneg hxy]
    linarith
  · simp only [max_eq_right (le_of_not_ge hx), max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
    have hyx : 0 ≤ y - x := by linarith
    rw [abs_sub_comm, abs_of_nonneg hyx]
    linarith
  · simp [max_eq_right (le_of_not_ge hx), max_eq_right (le_of_not_ge hy)]

/-- Every `[0,1]`-valued test has gap at most `tvBernoulli`, and the indicator of the
positive cells attains that value. So the cell formula is the supremum in the definition of `d`. -/
theorem tvBernoulli_isGreatest (p q u v : ℝ) :
    IsGreatest (bernoulliTests p q u v) (tvBernoulli p q u v) := by
  let d00 := (1 - p) * (1 - q) - (1 - u) * (1 - v)
  let d01 := (1 - p) * q - (1 - u) * v
  let d10 := p * (1 - q) - u * (1 - v)
  let d11 := p * q - u * v
  have hbd00 := posCoeff_bounds d00
  have hbd01 := posCoeff_bounds d01
  have hbd10 := posCoeff_bounds d10
  have hbd11 := posCoeff_bounds d11
  constructor
  · refine ⟨posCoeff d00, posCoeff d01, posCoeff d10, posCoeff d11,
      hbd00.1, hbd00.2, hbd01.1, hbd01.2, hbd10.1, hbd10.2, hbd11.1, hbd11.2, ?_⟩
    unfold tvBernoulli testGap
    rw [posCoeff_mul, posCoeff_mul, posCoeff_mul, posCoeff_mul]
  · intro g hg
    rcases hg with ⟨φ00, φ01, φ10, φ11, h00, h00', h01, h01', h10, h10', h11, h11', rfl⟩
    simpa [testGap] using
      expectation_le_tv h00 h00' h01 h01' h10 h10' h11 h11'

def tvAtoms (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) : ℝ :=
  max (a00 - b00) 0 + max (a01 - b01) 0 + max (a10 - b10) 0 + max (a11 - b11) 0

def atomGap (φ00 φ01 φ10 φ11 a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) : ℝ :=
  φ00 * (a00 - b00) + φ01 * (a01 - b01) + φ10 * (a10 - b10) + φ11 * (a11 - b11)

def atomTests (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) : Set ℝ :=
  {g | ∃ φ00 φ01 φ10 φ11 : ℝ,
    0 ≤ φ00 ∧ φ00 ≤ 1 ∧ 0 ≤ φ01 ∧ φ01 ≤ 1 ∧ 0 ≤ φ10 ∧ φ10 ≤ 1 ∧ 0 ≤ φ11 ∧ φ11 ≤ 1 ∧
      g = atomGap φ00 φ01 φ10 φ11 a00 a01 a10 a11 b00 b01 b10 b11}

theorem atomGap_le_tv {φ00 φ01 φ10 φ11 a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (h00 : 0 ≤ φ00) (h00' : φ00 ≤ 1) (h01 : 0 ≤ φ01) (h01' : φ01 ≤ 1)
    (h10 : 0 ≤ φ10) (h10' : φ10 ≤ 1) (h11 : 0 ≤ φ11) (h11' : φ11 ≤ 1) :
    atomGap φ00 φ01 φ10 φ11 a00 a01 a10 a11 b00 b01 b10 b11 ≤
      tvAtoms a00 a01 a10 a11 b00 b01 b10 b11 := by
  unfold atomGap tvAtoms
  have h00d := mul_le_posPart (d := a00 - b00) h00 h00'
  have h01d := mul_le_posPart (d := a01 - b01) h01 h01'
  have h10d := mul_le_posPart (d := a10 - b10) h10 h10'
  have h11d := mul_le_posPart (d := a11 - b11) h11 h11'
  linarith

theorem tvAtoms_isGreatest (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) :
    IsGreatest (atomTests a00 a01 a10 a11 b00 b01 b10 b11)
      (tvAtoms a00 a01 a10 a11 b00 b01 b10 b11) := by
  let d00 := a00 - b00
  let d01 := a01 - b01
  let d10 := a10 - b10
  let d11 := a11 - b11
  have hbd00 := posCoeff_bounds d00
  have hbd01 := posCoeff_bounds d01
  have hbd10 := posCoeff_bounds d10
  have hbd11 := posCoeff_bounds d11
  constructor
  · refine ⟨posCoeff d00, posCoeff d01, posCoeff d10, posCoeff d11,
      hbd00.1, hbd00.2, hbd01.1, hbd01.2, hbd10.1, hbd10.2, hbd11.1, hbd11.2, ?_⟩
    unfold tvAtoms atomGap
    rw [posCoeff_mul, posCoeff_mul, posCoeff_mul, posCoeff_mul]
  · intro g hg
    rcases hg with ⟨φ00, φ01, φ10, φ11, h00, h00', h01, h01', h10, h10', h11, h11', rfl⟩
    exact atomGap_le_tv h00 h00' h01 h01' h10 h10' h11 h11'

theorem fold_expectation {a00 a01 a10 a11 : ℝ}
    (hsum : a00 + a01 + a10 + a11 = 1) :
    a00 * (1 / 2) + a01 * 1 + a10 * 0 + a11 * (1 / 2) =
      (1 + (a01 - a10)) / 2 := by
  linarith

/-- For an arbitrary joint law of the two bits, a mean gap `δ` forces total variation
at least `δ / 2`. Here total variation is the supremum of test gaps on the four atoms. -/
theorem joint_tv_ge_half {δ a00 a01 a10 a11 b00 b01 b10 b11 : ℝ}
    (hsumA : a00 + a01 + a10 + a11 = 1) (hsumB : b00 + b01 + b10 + b11 = 1)
    (hδ : δ ≤ (a01 - a10) - (b01 - b10)) :
    δ / 2 ≤ tvAtoms a00 a01 a10 a11 b00 b01 b10 b11 := by
  have hA := fold_expectation hsumA
  have hB := fold_expectation hsumB
  have hgap : atomGap (1 / 2) 1 0 (1 / 2) a00 a01 a10 a11 b00 b01 b10 b11 =
      ((a01 - a10) - (b01 - b10)) / 2 := by
    unfold atomGap
    linarith
  have htest : atomGap (1 / 2) 1 0 (1 / 2) a00 a01 a10 a11 b00 b01 b10 b11 ≤
      tvAtoms a00 a01 a10 a11 b00 b01 b10 b11 :=
    atomGap_le_tv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- The dependent pair on `(0,1)` and `(1,0)` has distance `(δ+ε)/2`. -/
theorem dependent_pair_distance {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    let a01 := (1 + δ) / 2
    let a10 := (1 - δ) / 2
    let b01 := (1 - ε) / 2
    let b10 := (1 + ε) / 2
    a01 - a10 = δ ∧ b01 - b10 = -ε ∧
      tvAtoms 0 a01 a10 0 0 b01 b10 0 = (δ + ε) / 2 := by
  intro a01 a10 b01 b10
  refine ⟨by ring, by ring, ?_⟩
  have h01 : a01 - b01 = (δ + ε) / 2 := by ring
  have h10 : a10 - b10 = -((δ + ε) / 2) := by ring
  unfold tvAtoms
  rw [h01, h10]
  have hpos : 0 ≤ (δ + ε) / 2 := by linarith
  have hneg : -((δ + ε) / 2) ≤ 0 := by linarith
  simp [max_eq_left hpos, max_eq_right hneg, max_eq_right (show (0 : ℝ) - 0 ≤ 0 by norm_num)]

/-- For `0 < δ < 1` the extremal pair is not a product: the `(1,1)` cell is empty,
while both marginals charge `{1}`. -/
theorem dependent_not_product {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (0 : ℝ) < ((1 - δ) / 2) * ((1 + δ) / 2) ∧
      ((1 - δ) / 2) * ((1 + δ) / 2) = (1 - δ ^ 2) / 4 := by
  constructor
  · nlinarith
  · ring

theorem kappa_lt_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : kappa δ < δ := by
  by_cases h : δ ≤ (3 : ℝ) / 4
  · have hkappa : kappa δ = 1 - Real.sqrt (1 - δ) := by
      unfold kappa
      rw [if_pos h]
    rw [hkappa]
    set s := Real.sqrt (1 - δ)
    have hs : s ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    have hs1 : s < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - δ < 1)
    have hs0 : 0 < s := by
      have hne : s ≠ 0 := by
        intro hz
        have : s ^ 2 = 0 := by rw [hz]; ring
        linarith [hs]
      exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
    have hsqlt : s ^ 2 < s := by
      have hmul := mul_lt_mul_of_pos_left hs1 hs0
      have : s * s = s ^ 2 := by ring
      linarith
    have hdelta : 1 - s ^ 2 = δ := by rw [hs]; ring
    have : 1 - s < 1 - s ^ 2 := by linarith
    linarith
  · push_neg at h
    have hkappa : kappa δ = δ - 1 / 4 := by
      unfold kappa
      rw [if_neg (not_le.mpr h)]
    linarith

theorem kappa_gt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : δ / 2 < kappa δ := by
  by_cases h : δ ≤ (3 : ℝ) / 4
  · have hkappa : kappa δ = 1 - Real.sqrt (1 - δ) := by
      unfold kappa
      rw [if_pos h]
    rw [hkappa]
    set s := Real.sqrt (1 - δ)
    have hs : s ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    have hs1 : s < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hsq : 0 < (s - 1) ^ 2 := by
      have : s - 1 ≠ 0 := by linarith
      exact sq_pos_of_ne_zero this
    have : 0 < (s - 1) ^ 2 := hsq
    have : δ / 2 < 1 - s := by
      nlinarith [hs]
    linarith
  · push_neg at h
    have hkappa : kappa δ = δ - 1 / 4 := by
      unfold kappa
      rw [if_neg (not_le.mpr h)]
    linarith

/-- In the agreeing-cell case, every null product is at least `(1-p) - s` away. -/
theorem agreeing_cell_lower {p q u v : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ≤ u)
    (hagree : 1 / 4 ≤ (1 - p) * (1 - q)) :
    (1 - p) - Real.sqrt ((1 - p) * (1 - q)) ≤ tvBernoulli p q u v := by
  set s := Real.sqrt ((1 - p) * (1 - q))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs12 : 1 / 2 ≤ s := by
    have : (1 / 2) ^ 2 ≤ (1 - p) * (1 - q) := by nlinarith
    exact sqrt_ge_of_sq hs0 (by norm_num) (by
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ (1 - p) * (1 - q))]
      nlinarith)
  have hs1 : s ≤ 1 := by
    have : (1 - p) * (1 - q) ≤ 1 := by nlinarith
    have : s ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
    simpa using this
  set c := 1 - 1 / (2 * s)
  have hc0 : 0 ≤ c := by
    have : 1 / (2 * s) ≤ 1 := by
      have hspos : 0 < s := by linarith
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * s)]
      linarith
    linarith
  have hc1 : c ≤ 1 := by
    have : 0 ≤ 1 / (2 * s) := by positivity
    linarith
  have hquad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x - (1 - c) * x ^ 2 ≤ s / 2 := by
    intro x _ _
    have hb : 1 - c = 1 / (2 * s) := by simp [c]
    have hmax : x - (1 / (2 * s)) * x ^ 2 ≤ s / 2 := by
      have hspos : 0 < s := by linarith
      have : s / 2 - (x - (1 / (2 * s)) * x ^ 2) = (1 / (2 * s)) * (x - s) ^ 2 := by
        field_simp; ring
      nlinarith [sq_nonneg (x - s)]
    simpa [hb] using hmax
  have hEQ : (1 - u) * (c + (1 - c) * v) ≤ s / 2 := by
    have hvx : v ≤ u := by linarith
    have hcmp : c + (1 - c) * v ≤ c + (1 - c) * u := by nlinarith [hvx, hc1]
    have hmul : (1 - u) * (c + (1 - c) * v) ≤ (1 - u) * (c + (1 - c) * u) :=
      mul_le_mul_of_nonneg_left hcmp (by linarith [hu1])
    have hid : (1 - u) * (c + (1 - c) * u) = (1 - u) - (1 - c) * (1 - u) ^ 2 := by ring
    have := hquad (1 - u) (by linarith) (by linarith)
    linarith
  have hEP : (1 - p) * (1 - q) * c + (1 - p) * q = (1 - p) - s / 2 := by
    have hs2 : s ^ 2 = (1 - p) * (1 - q) := Real.sq_sqrt (by nlinarith)
    have hspos : s ≠ 0 := by linarith
    have hcancel : s ^ 2 * (1 / (2 * s)) = s / 2 := by field_simp [hspos]
    calc
      (1 - p) * (1 - q) * c + (1 - p) * q
          = s ^ 2 * (1 - 1 / (2 * s)) + (1 - p) * q := by rw [hs2]
      _ = s ^ 2 - s ^ 2 * (1 / (2 * s)) + (1 - p) * q := by ring
      _ = s ^ 2 - s / 2 + (1 - p) * q := by rw [hcancel]
      _ = (1 - p) * (1 - q) - s / 2 + (1 - p) * q := by rw [hs2]
      _ = (1 - p) - s / 2 := by ring
  have hgap : (1 - p) - s ≤
      (1 - p) * (1 - q) * c + (1 - p) * q -
        ((1 - u) * (1 - v) * c + (1 - u) * v) := by
    have hnullform : (1 - u) * (1 - v) * c + (1 - u) * v =
        (1 - u) * (c + (1 - c) * v) := by ring
    linarith [hEP, hEQ, hnullform]
  have htest : (1 - p) * (1 - q) * c + (1 - p) * q -
      ((1 - u) * (1 - v) * c + (1 - u) * v) ≤ tvBernoulli p q u v := by
    have := expectation_le_tv (φ00 := c) (φ01 := 1) (φ10 := 0) (φ11 := 0)
      (p := p) (q := q) (u := u) (v := v) hc0 hc1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hrewrite :
        c * ((1 - p) * (1 - q) - (1 - u) * (1 - v)) +
            1 * ((1 - p) * q - (1 - u) * v) +
            0 * (p * (1 - q) - u * (1 - v)) +
            0 * (p * q - u * v)
          = (1 - p) * (1 - q) * c + (1 - p) * q -
            ((1 - u) * (1 - v) * c + (1 - u) * v) := by ring
    linarith [this, hrewrite]
  linarith [hgap, htest]

theorem agreeing_cell_attained {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hpq : p ≤ q) (hagree : 1 / 4 ≤ (1 - p) * (1 - q)) :
    let s := Real.sqrt ((1 - p) * (1 - q))
    tvBernoulli p q (1 - s) (1 - s) = (1 - p) - s := by
  intro s
  have hs : s ^ 2 = (1 - p) * (1 - q) := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h10sign : 1 - q ≤ s := cell10_root hpq hq1
  have h11sign : s ≤ ((1 - p) + (1 - q)) / 2 := sqrt_am_gm (by linarith) (by linarith)
  have hcancel : 1 - (1 - s) = s := by ring
  have h10le : (1 - q) - s ≤ 0 := by linarith [h10sign]
  have h11le : 2 * s + p + q - 2 ≤ 0 := by linarith [h11sign]
  have h01ge : 0 ≤ (1 - p) - s := by
    have hsq : s ^ 2 ≤ (1 - p) ^ 2 := by nlinarith [hs, hpq]
    have : s ≤ 1 - p := sqrt_ge_of_sq (by linarith) hs0 hsq
    linarith
  unfold tvBernoulli
  rw [hcancel]
  have h00 : (1 - p) * (1 - q) - s * s = 0 := by nlinarith [hs]
  have h01 : (1 - p) * q - s * (1 - s) = (1 - p) - s := by nlinarith [hs]
  have h10 : p * (1 - q) - (1 - s) * s = (1 - q) - s := by nlinarith [hs]
  have h11 : p * q - (1 - s) * (1 - s) = 2 * s + p + q - 2 := by nlinarith [hs]
  rw [h00, h01, h10, h11, max_eq_right (show (0 : ℝ) ≤ 0 by norm_num),
    max_eq_left h01ge, max_eq_right h10le, max_eq_right h11le]
  ring

/-- The distance from one product law to the closed null half-plane. -/
def rho (p q : ℝ) : ℝ :=
  if 1 / 4 ≤ (1 - p) * (1 - q) then (1 - p) - Real.sqrt ((1 - p) * (1 - q))
  else if 1 / 4 ≤ p * q then q - Real.sqrt (p * q)
  else (1 - p) * q - 1 / 4

def nullDistances (p q : ℝ) : Set ℝ :=
  {d | ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ v ≤ u ∧ d = tvBernoulli p q u v}

theorem indicator_cell_lower {p q u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (huv : v ≤ u) :
    (1 - p) * q - 1 / 4 ≤ tvBernoulli p q u v := by
  have hnull : (1 - u) * v ≤ 1 / 4 := null_cell_quarter hu0 hu1 hv0 hv1 huv
  have := expectation_le_tv (φ00 := 0) (φ01 := 1) (φ10 := 0) (φ11 := 0)
    (p := p) (q := q) (u := u) (v := v)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_mul, one_mul, add_zero, zero_add] at this
  linarith

theorem third_case_attained {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hpq : p ≤ q) (h1 : (1 - p) * (1 - q) ≤ 1 / 4) (h2 : p * q ≤ 1 / 4) :
    tvBernoulli p q (1 / 2) (1 / 2) = (1 - p) * q - 1 / 4 := by
  have hp2 : p ≤ 1 / 2 := by
    by_contra hgt
    have hp : 1 / 2 < p := lt_of_not_ge hgt
    have : 1 / 4 < p * q := by nlinarith
    linarith
  have h10mass : p * (1 - q) ≤ 1 / 4 := by
    have hle : p * (1 - q) ≤ p * (1 - p) := by nlinarith
    have hquad : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    linarith
  have h01mass : 1 / 4 ≤ (1 - p) * q := by
    have hsum : (1 - p) * (1 - q) + (1 - p) * q + p * (1 - q) + p * q = 1 := by ring
    linarith
  unfold tvBernoulli
  have h00 : (1 - p) * (1 - q) - (1 - 1 / 2) * (1 - 1 / 2) ≤ 0 := by linarith
  have h01 : (1 - p) * q - (1 - 1 / 2) * (1 / 2) = (1 - p) * q - 1 / 4 := by ring
  have h10 : p * (1 - q) - (1 / 2) * (1 - 1 / 2) ≤ 0 := by linarith
  have h11 : p * q - (1 / 2) * (1 / 2) ≤ 0 := by linarith
  have h01ge : 0 ≤ (1 - p) * q - 1 / 4 := by linarith
  rw [max_eq_right h00, h01, max_eq_right h10, max_eq_right h11, max_eq_left h01ge]
  ring

/-- Equation (the three-case distance): for `q ≥ p`, the distance from
`Bernoulli(p) ⊗ Bernoulli(q)` to the closed null half-plane equals `rho p q`. -/
theorem rho_isLeast {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q) : IsLeast (nullDistances p q) (rho p q) := by
  by_cases h1 : 1 / 4 ≤ (1 - p) * (1 - q)
  · have hrho : rho p q = (1 - p) - Real.sqrt ((1 - p) * (1 - q)) := by
      unfold rho
      rw [if_pos h1]
    rw [hrho]
    constructor
    · let s := Real.sqrt ((1 - p) * (1 - q))
      refine ⟨1 - s, 1 - s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : s ≤ 1 := by
          have : (1 - p) * (1 - q) ≤ 1 := by nlinarith
          simpa [s, Real.sqrt_one] using Real.sqrt_le_sqrt this
        linarith [Real.sqrt_nonneg ((1 - p) * (1 - q))]
      · have : 0 ≤ s := Real.sqrt_nonneg _
        linarith
      · have : s ≤ 1 := by
          have : (1 - p) * (1 - q) ≤ 1 := by nlinarith
          simpa [s, Real.sqrt_one] using Real.sqrt_le_sqrt this
        linarith [Real.sqrt_nonneg ((1 - p) * (1 - q))]
      · have : 0 ≤ s := Real.sqrt_nonneg _
        linarith
      · exact le_rfl
      · exact (agreeing_cell_attained hp0 hp1 hq0 hq1 hpq h1).symm
    · intro d hd
      rcases hd with ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
      exact agreeing_cell_lower hp0 hp1 hq0 hq1 hu0 hu1 hv0 hv1 huv h1
  · by_cases h2 : 1 / 4 ≤ p * q
    · have hrho : rho p q = q - Real.sqrt (p * q) := by
        unfold rho
        rw [if_neg h1, if_pos h2]
      rw [hrho]
      set s := Real.sqrt (p * q)
      have hrev_agree : 1 / 4 ≤ (1 - (1 - q)) * (1 - (1 - p)) := by
        have : (1 - (1 - q)) * (1 - (1 - p)) = p * q := by ring
        linarith
      constructor
      · refine ⟨s, s, Real.sqrt_nonneg _, ?_, Real.sqrt_nonneg _, ?_, le_rfl, ?_⟩
        · have : p * q ≤ 1 := by nlinarith
          simpa [s, Real.sqrt_one] using Real.sqrt_le_sqrt this
        · have : p * q ≤ 1 := by nlinarith
          simpa [s, Real.sqrt_one] using Real.sqrt_le_sqrt this
        · have hatt := agreeing_cell_attained (p := 1 - q) (q := 1 - p)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hrev_agree
          have hsqrt : Real.sqrt ((1 - (1 - q)) * (1 - (1 - p))) = s := by
            have hprod : (1 - (1 - q)) * (1 - (1 - p)) = p * q := by ring
            rw [hprod]
          have htv := tv_reflect (1 - q) (1 - p)
            (1 - Real.sqrt ((1 - (1 - q)) * (1 - (1 - p))))
            (1 - Real.sqrt ((1 - (1 - q)) * (1 - (1 - p))))
          rw [hsqrt] at htv hatt
          have hcancel' : tvBernoulli p q s s =
              tvBernoulli (1 - (1 - p)) (1 - (1 - q)) (1 - (1 - s)) (1 - (1 - s)) := by
            congr <;> ring
          exact (hcancel'.trans htv |>.trans hatt |>.trans (by ring : (1 - (1 - q)) - s = q - s)).symm
      · intro d hd
        rcases hd with ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
        have hlow := agreeing_cell_lower (p := 1 - q) (q := 1 - p) (u := 1 - v) (v := 1 - u)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) hrev_agree
        have hsqrt : Real.sqrt ((1 - (1 - q)) * (1 - (1 - p))) = s := by
          have hprod : (1 - (1 - q)) * (1 - (1 - p)) = p * q := by ring
          rw [hprod]
        have hq' : (1 : ℝ) - (1 - q) = q := by ring
        rw [hsqrt, hq'] at hlow
        have htv := tv_reflect p q u v
        linarith
    · have hrho : rho p q = (1 - p) * q - 1 / 4 := by
        unfold rho
        rw [if_neg h1, if_neg h2]
      rw [hrho]
      have h1le : (1 - p) * (1 - q) ≤ 1 / 4 := le_of_not_ge h1
      have h2le : p * q ≤ 1 / 4 := le_of_not_ge h2
      constructor
      · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩
        exact (third_case_attained hp0 hp1 hq0 hq1 hpq h1le h2le).symm
      · intro d hd
        rcases hd with ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
        exact indicator_cell_lower hu0 hu1 hv0 hv1 huv

def productDistances (δ : ℝ) : Set ℝ :=
  {d | ∃ p q u v : ℝ,
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ p + δ ≤ q ∧
      0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ v ≤ u ∧ d = tvBernoulli p q u v}

theorem sqrt_one_sub_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (1 - δ) < 1 := by
  have hsq : Real.sqrt (1 - δ) ^ 2 < 1 ^ 2 := by
    rw [Real.sq_sqrt (by linarith), one_pow]
    linarith
  have hlt := (sq_lt_sq).mp hsq
  simpa [abs_of_nonneg (Real.sqrt_nonneg (1 - δ)),
    abs_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)] using hlt

theorem one_sub_sqrt_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < 1 - Real.sqrt (1 - δ) ∧ 1 - Real.sqrt (1 - δ) ≤ 1 := by
  have hlt := sqrt_one_sub_lt_one hδ0 hδ1
  have hnn := Real.sqrt_nonneg (1 - δ)
  constructor <;> linarith

/-- `κ(δ)` is the least product-law distance from the margin to the closed null half-plane. -/
theorem kappa_isLeast {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsLeast (productDistances δ) (kappa δ) := by
  constructor
  · by_cases h : δ ≤ (3 : ℝ) / 4
    · have hbnd := one_sub_sqrt_bounds hδ0 hδ1
      refine ⟨0, δ, 1 - Real.sqrt (1 - δ), 1 - Real.sqrt (1 - δ),
        by norm_num, by norm_num, by linarith, hδ1, by linarith,
        le_of_lt hbnd.1, hbnd.2, le_of_lt hbnd.1, hbnd.2, le_rfl,
        (kappa_corner_low hδ0 h).symm⟩
    · push_neg at h
      refine ⟨0, δ, 1 / 2, 1 / 2, by norm_num, by norm_num, hδ0.le, hδ1, by linarith,
        by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩
      exact (kappa_corner_high (le_of_lt h) hδ1).symm
  · intro d hd
    rcases hd with ⟨p, q, u, v, hp0, hp1, hq0, hq1, hmargin, hu0, hu1, hv0, hv1, huv, rfl⟩
    exact tv_ge_kappa hδ0 hδ1 hp0 hp1 hq0 hq1 hmargin hu0 hu1 hv0 hv1 huv

theorem tv_perturb_v {p q u v η : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη : 0 ≤ η) :
    tvBernoulli p q u (v - η) ≤ tvBernoulli p q u v + 4 * η := by
  have h00 : |(1 - u) * (1 - (v - η)) - (1 - u) * (1 - v)| ≤ η := by
    have : (1 - u) * (1 - (v - η)) - (1 - u) * (1 - v) = (1 - u) * η := by ring
    rw [this, abs_mul, abs_of_nonneg hη]
    have : |1 - u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith [abs_nonneg (1 - u)]
  have h01 : |(1 - u) * (v - η) - (1 - u) * v| ≤ η := by
    have : (1 - u) * (v - η) - (1 - u) * v = -((1 - u) * η) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hη]
    have : |1 - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (1 - u)]
  have h10 : |u * (1 - (v - η)) - u * (1 - v)| ≤ η := by
    have : u * (1 - (v - η)) - u * (1 - v) = u * η := by ring
    rw [this, abs_mul, abs_of_nonneg hη, abs_of_nonneg hu0]
    nlinarith
  have h11 : |u * (v - η) - u * v| ≤ η := by
    have : u * (v - η) - u * v = -(u * η) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hη, abs_of_nonneg hu0]
    nlinarith
  have hd00 : |((1 - p) * (1 - q) - (1 - u) * (1 - (v - η))) -
      ((1 - p) * (1 - q) - (1 - u) * (1 - v))| ≤ η := by
    have : ((1 - p) * (1 - q) - (1 - u) * (1 - (v - η))) -
        ((1 - p) * (1 - q) - (1 - u) * (1 - v)) =
        -((1 - u) * (1 - (v - η)) - (1 - u) * (1 - v)) := by ring
    rw [this, abs_neg]
    exact h00
  have hd01 : |((1 - p) * q - (1 - u) * (v - η)) - ((1 - p) * q - (1 - u) * v)| ≤ η := by
    have : ((1 - p) * q - (1 - u) * (v - η)) - ((1 - p) * q - (1 - u) * v) =
        -((1 - u) * (v - η) - (1 - u) * v) := by ring
    rw [this, abs_neg]
    exact h01
  have hd10 : |(p * (1 - q) - u * (1 - (v - η))) - (p * (1 - q) - u * (1 - v))| ≤ η := by
    have : (p * (1 - q) - u * (1 - (v - η))) - (p * (1 - q) - u * (1 - v)) =
        -(u * (1 - (v - η)) - u * (1 - v)) := by ring
    rw [this, abs_neg]
    exact h10
  have hd11 : |(p * q - u * (v - η)) - (p * q - u * v)| ≤ η := by
    have : (p * q - u * (v - η)) - (p * q - u * v) = -(u * (v - η) - u * v) := by ring
    rw [this, abs_neg]
    exact h11
  have bump {x y : ℝ} (h : |x - y| ≤ η) : max x 0 ≤ max y 0 + η := by
    have hsub : |max x 0 - max y 0| ≤ η := le_trans (abs_max0_sub x y) h
    simpa [add_comm] using sub_le_iff_le_add.mp (abs_le.mp hsub).2
  unfold tvBernoulli
  have b00 := bump hd00
  have b01 := bump hd01
  have b10 := bump hd10
  have b11 := bump hd11
  linarith

def strictDistances (δ : ℝ) : Set ℝ :=
  {d | ∃ p q u v : ℝ,
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ p + δ ≤ q ∧
      0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ v < u ∧ d = tvBernoulli p q u v}

/-- The infimum over the strict half-plane `{v < u}` equals `κ(δ)`.
The value is not a minimum: the minimizing nulls of the closed problem have `u = v`. -/
theorem kappa_strict_inf {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sInf (strictDistances δ) = kappa δ := by
  have hge : ∀ d ∈ strictDistances δ, kappa δ ≤ d := by
    intro d hd
    rcases hd with ⟨p, q, u, v, hp0, hp1, hq0, hq1, hmargin, hu0, hu1, hv0, hv1, huv, rfl⟩
    exact tv_ge_kappa hδ0 hδ1 hp0 hp1 hq0 hq1 hmargin hu0 hu1 hv0 hv1 (le_of_lt huv)
  have hne : (strictDistances δ).Nonempty := by
    by_cases h : δ ≤ (3 : ℝ) / 4
    · let v0 := 1 - Real.sqrt (1 - δ)
      have hbnd := one_sub_sqrt_bounds hδ0 hδ1
      have hv0 : 0 < v0 := hbnd.1
      refine ⟨tvBernoulli 0 δ v0 (v0 / 2), 0, δ, v0, v0 / 2, by norm_num, by norm_num,
        by linarith, hδ1, by linarith, le_of_lt hv0, hbnd.2, by linarith, by linarith,
        by linarith, rfl⟩
    · push_neg at h
      refine ⟨tvBernoulli 0 δ (1 / 2) (1 / 4), 0, δ, 1 / 2, 1 / 4, by norm_num, by norm_num,
        hδ0.le, hδ1, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, rfl⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne hge ?_
  intro w hw
  by_cases h : δ ≤ (3 : ℝ) / 4
  · let v0 := 1 - Real.sqrt (1 - δ)
    have hv0 : 0 < v0 := (one_sub_sqrt_bounds hδ0 hδ1).1
    have hbase : tvBernoulli 0 δ v0 v0 = kappa δ := kappa_corner_low hδ0 h
    set η := min (v0 / 2) ((w - kappa δ) / 8)
    have hηpos : 0 < η := by
      have : 0 < w - kappa δ := by linarith
      have : 0 < v0 / 2 := by linarith
      exact lt_min (by linarith) (by linarith)
    have hηle : η ≤ (w - kappa δ) / 8 := min_le_right _ _
    have hηv : η ≤ v0 / 2 := min_le_left _ _
    have hbnd := one_sub_sqrt_bounds hδ0 hδ1
    have hlip := tv_perturb_v (p := 0) (q := δ) (u := v0) (v := v0) (η := η)
      (le_of_lt hv0) hbnd.2 (le_of_lt hηpos)
    have hclose : tvBernoulli 0 δ v0 (v0 - η) < w := by
      have : tvBernoulli 0 δ v0 (v0 - η) ≤ kappa δ + 4 * η := by linarith [hbase]
      have : 4 * η ≤ (w - kappa δ) / 2 := by linarith
      linarith
    have hvshift : v0 / 2 ≤ v0 - η := by
      rw [← sub_half v0]
      exact sub_le_sub_left hηv v0
    have hvnonneg : 0 ≤ v0 - η := le_trans (le_of_lt (half_pos hv0)) hvshift
    have hvlt : v0 - η < v0 := sub_lt_self v0 hηpos
    refine ⟨tvBernoulli 0 δ v0 (v0 - η), ?_, hclose⟩
    refine ⟨0, δ, v0, v0 - η, by norm_num, by norm_num, hδ0.le, hδ1, le_of_eq (zero_add δ),
      le_of_lt hv0, hbnd.2, hvnonneg, le_trans (le_of_lt hvlt) hbnd.2, hvlt, rfl⟩
  · push_neg at h
    have hbase : tvBernoulli 0 δ (1 / 2) (1 / 2) = kappa δ :=
      kappa_corner_high (le_of_lt h) hδ1
    set η := min ((1 / 2 : ℝ) / 2) ((w - kappa δ) / 8)
    have hηpos : 0 < η := by
      have : 0 < w - kappa δ := by linarith
      exact lt_min (by norm_num) (by linarith)
    have hηle : η ≤ (w - kappa δ) / 8 := min_le_right _ _
    have hlip := tv_perturb_v (p := 0) (q := δ) (u := 1 / 2) (v := 1 / 2) (η := η)
      (by norm_num) (by norm_num) (le_of_lt hηpos)
    have hclose : tvBernoulli 0 δ (1 / 2) (1 / 2 - η) < w := by
      have : tvBernoulli 0 δ (1 / 2) (1 / 2 - η) ≤ kappa δ + 4 * η := by linarith [hbase]
      linarith
    refine ⟨tvBernoulli 0 δ (1 / 2) (1 / 2 - η), ?_, hclose⟩
    refine ⟨0, δ, 1 / 2, 1 / 2 - η, by norm_num, by norm_num, hδ0.le, hδ1, by linarith,
      by norm_num, by norm_num, ?_, ?_, by linarith, rfl⟩
    · have : η ≤ (1 / 2) / 2 := min_le_left _ _
      linarith
    · have : η ≤ (1 / 2) / 2 := min_le_left _ _
      linarith

end

end Testability
