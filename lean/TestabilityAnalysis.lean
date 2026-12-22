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
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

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
open scoped ENNReal Pointwise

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

lemma quantile_set_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    {x | τ ≤ μ.real (Iic x)}.Nonempty ∧ BddBelow {x | τ ≤ μ.real (Iic x)} := by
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
  exact ⟨hne, hbd⟩

/-- A pointwise smaller distribution function has a weakly larger quantile. -/
theorem quantile_mono_of_cdf_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hcdf : ∀ t, ν.real (Iic t) ≤ μ.real (Iic t)) :
    quantileOf (fun x => μ.real (Iic x)) τ ≤ quantileOf (fun x => ν.real (Iic x)) τ := by
  have hμ := quantile_set_bounds μ hτ0 hτ1
  have hν := quantile_set_bounds ν hτ0 hτ1
  refine csInf_le_csInf hμ.2 hν.1 ?_
  intro x hx
  exact le_trans hx (hcdf x)

/-- If `L ≤ X` almost surely, the quantile of `L` is at most the quantile of `X`. -/
theorem quantile_le_of_ae_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L X : Ω → ℝ) (hL : Measurable L) (hX : Measurable X)
    (hle : ∀ᵐ ω ∂μ, L ω ≤ X ω) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantileOf (fun x => (μ.map L).real (Iic x)) τ ≤
      quantileOf (fun x => (μ.map X).real (Iic x)) τ := by
  have : IsProbabilityMeasure (μ.map L) := inferInstance
  have : IsProbabilityMeasure (μ.map X) := inferInstance
  refine quantile_mono_of_cdf_le (μ.map L) (μ.map X) hτ0 hτ1 ?_
  intro t
  exact stoch_dom_of_ae_le μ L X hL hX hle t

/-- Every placement above `L` has quantile at least `c` exactly when `L` does. -/
theorem quantile_placement_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → ℝ) (hL : Measurable L) {τ c : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ X : Ω → ℝ, Measurable X → (∀ᵐ ω ∂μ, L ω ≤ X ω) →
        c ≤ quantileOf (fun x => (μ.map X).real (Iic x)) τ) ↔
      c ≤ quantileOf (fun x => (μ.map L).real (Iic x)) τ := by
  constructor
  · intro h
    exact h L hL (Filter.Eventually.of_forall fun _ => le_rfl)
  · intro hLq X hX hle
    exact hLq.trans (quantile_le_of_ae_le μ L X hL hX hle hτ0 hτ1)

/-- If `X ≤ U` almost surely, the quantile of `X` is at most the quantile of `U`. -/
theorem quantile_upper_of_ae_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X U : Ω → ℝ) (hX : Measurable X) (hU : Measurable U)
    (hle : ∀ᵐ ω ∂μ, X ω ≤ U ω) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantileOf (fun x => (μ.map X).real (Iic x)) τ ≤
      quantileOf (fun x => (μ.map U).real (Iic x)) τ :=
  quantile_le_of_ae_le μ X U hX hU hle hτ0 hτ1

/-- A distribution-function margin strictly below `τ` puts the quantile strictly above `t`. -/
theorem quantile_gt_of_cdf_margin (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {τ t δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ : 0 < δ)
    (hmargin : μ.real (Iic t) ≤ τ - δ) :
    quantileOf (fun x => μ.real (Iic x)) τ > t := by
  have hlt : μ.real (Iic t) < τ := by linarith
  exact (quantile_gt_iff_cdf_lt μ hτ0 hτ1).2 hlt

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

lemma gap_abs_le_one {p φ μ : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hφ : φ ∈ testBox) :
    |gap p φ μ| ≤ 1 := by
  have hφb : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1 := by
    intro i
    have : φ i ∈ Icc (0 : ℝ) 1 := hφ i trivial
    simpa using this
  have hle : gap p φ μ ≤ 1 := by
    have : gap p φ μ ≤ ∑ i, max (p i - μ i) 0 := gap_le_posPart p φ μ hφ
    have hsum : ∑ i, max (p i - μ i) 0 ≤ ∑ i, p i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have : max (p i - μ i) 0 ≤ p i := max_le (by linarith [hμ0 i]) (hp0 i)
      exact this
    linarith
  have hge : -1 ≤ gap p φ μ := by
    have hswap : gap μ φ p = -gap p φ μ := by
      unfold gap
      simp [mul_sub, Finset.sum_sub_distrib]
    have : gap μ φ p ≤ 1 := by
      have hpos : gap μ φ p ≤ ∑ i, max (μ i - p i) 0 := gap_le_posPart μ φ p hφ
      have hsum : ∑ i, max (μ i - p i) 0 ≤ ∑ i, μ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact max_le (by linarith [hp0 i]) (hμ0 i)
      linarith
    linarith
  exact abs_le.mpr ⟨hge, hle⟩

/-- On a finite sample space, Sion's minimax equality holds for a convex set of
mixtures that need not be compact. The test set is the compact box `[0,1]^ι`. -/
theorem finite_sion_minimax (p : ι → ℝ) {Y : Set (ι → ℝ)}
    (hYne : Y.Nonempty) (hYconv : Convex ℝ Y)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hY0 : ∀ μ ∈ Y, ∀ i, 0 ≤ μ i) (hY1 : ∀ μ ∈ Y, ∑ i, μ i = 1) :
    sInf {t | ∃ φ ∈ testBox, t = sSup {g | ∃ μ ∈ Y, -gap p φ μ = g}} =
      sSup {t | ∃ μ ∈ Y, t = sInf {g | ∃ φ ∈ testBox, -gap p φ μ = g}} := by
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
  have hbound : ∀ φ ∈ testBox, ∀ μ ∈ Y, |f φ μ| ≤ 1 := by
    intro φ hφ μ hμ
    simpa [f, abs_neg] using gap_abs_le_one hp0 hp1 (hY0 μ hμ) (hY1 μ hμ) hφ
  let sup_y : (ι → ℝ) → ℝ := fun φ => sSup {g | ∃ μ ∈ Y, f φ μ = g}
  let inf_x : (ι → ℝ) → ℝ := fun μ => sInf {g | ∃ φ ∈ testBox, f φ μ = g}
  have hsup_y : ∀ φ ∈ testBox, IsLUB {g | ∃ μ ∈ Y, f φ μ = g} (sup_y φ) := by
    intro φ hφ
    refine isLUB_csSup ?_ ?_
    · obtain ⟨μ, hμ⟩ := hYne
      exact ⟨f φ μ, μ, hμ, rfl⟩
    · refine ⟨1, ?_⟩
      intro g hg
      rcases hg with ⟨μ, hμ, rfl⟩
      exact (abs_le.mp (hbound φ hφ μ hμ)).2
  have hinf_x : ∀ μ ∈ Y, IsGLB {g | ∃ φ ∈ testBox, f φ μ = g} (inf_x μ) := by
    intro μ hμ
    refine isGLB_csInf ?_ ?_
    · refine ⟨f (fun _ => 0) μ, ?_⟩
      refine ⟨fun _ => 0, ?_, rfl⟩
      intro i _
      simp
    · refine ⟨-1, ?_⟩
      intro g hg
      rcases hg with ⟨φ, hφ, rfl⟩
      exact (abs_le.mp (hbound φ hφ μ hμ)).1
  have hsup_ne : {t | ∃ φ ∈ testBox, t = sup_y φ}.Nonempty := by
    refine ⟨sup_y (fun _ => 0), fun _ => 0, ?_, rfl⟩
    intro i _
    simp [testBox]
  have hsup_bdd : BddBelow {t | ∃ φ ∈ testBox, t = sup_y φ} := by
    refine ⟨-1, ?_⟩
    intro t ht
    rcases ht with ⟨φ, hφ, rfl⟩
    have hmem : f φ hYne.choose ∈ {g | ∃ μ ∈ Y, f φ μ = g} :=
      ⟨hYne.choose, hYne.choose_spec, rfl⟩
    have hle : -1 ≤ f φ hYne.choose := (abs_le.mp (hbound φ hφ _ hYne.choose_spec)).1
    exact hle.trans (le_csSup ⟨1, by
      intro g hg
      rcases hg with ⟨μ, hμ, rfl⟩
      exact (abs_le.mp (hbound φ hφ μ hμ)).2⟩ hmem)
  have hinf_ne : {t | ∃ μ ∈ Y, t = inf_x μ}.Nonempty := by
    obtain ⟨μ, hμ⟩ := hYne
    exact ⟨inf_x μ, μ, hμ, rfl⟩
  have hinf_bdd : BddAbove {t | ∃ μ ∈ Y, t = inf_x μ} := by
    refine ⟨1, ?_⟩
    intro t ht
    rcases ht with ⟨μ, hμ, rfl⟩
    have hzero : (fun _ : ι => (0 : ℝ)) ∈ testBox := by
      intro i _
      simp
    have hmem : f (fun _ => 0) μ ∈ {g | ∃ φ ∈ testBox, f φ μ = g} :=
      ⟨fun _ => 0, hzero, rfl⟩
    have hle : f (fun _ => 0) μ ≤ 1 := (abs_le.mp (hbound _ hzero μ hμ)).2
    exact (csInf_le ⟨-1, by
      intro g hg
      rcases hg with ⟨φ, hφ, rfl⟩
      exact (abs_le.mp (hbound φ hφ μ hμ)).1⟩ hmem).trans hle
  have hsup_set : {x | ∃ φ ∈ testBox, sup_y φ = x} = {t | ∃ φ ∈ testBox, t = sup_y φ} := by
    ext t
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨φ, hφ, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨φ, hφ, rfl⟩
  have hinf_set : {x | ∃ μ ∈ Y, inf_x μ = x} = {t | ∃ μ ∈ Y, t = inf_x μ} := by
    ext t
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨μ, hμ, rfl⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨μ, hμ, rfl⟩
  have hmin := Sion.minimax testBox_nonempty testBox_compact hfy hfy' hYconv hfx hfx'
    testBox_convex sup_y hsup_y (sInf {t | ∃ φ ∈ testBox, t = sup_y φ})
    (by simpa [hsup_set] using isGLB_csInf hsup_ne hsup_bdd) inf_x hinf_x
    (sSup {t | ∃ μ ∈ Y, t = inf_x μ})
    (by simpa [hinf_set] using isLUB_csSup hinf_ne hinf_bdd)
  unfold sup_y inf_x f at hmin
  exact hmin

/-- If the positive-part distance from `p` to a convex set of probability vectors
has positive infimum, one `[0,1]`-valued test has a strictly positive gap against
every point of that set. Compactness of the mixture set is not used. -/
theorem finite_sion_positive_gap (p : ι → ℝ) {Y : Set (ι → ℝ)}
    (hYne : Y.Nonempty) (hYconv : Convex ℝ Y)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hY0 : ∀ μ ∈ Y, ∀ i, 0 ≤ μ i) (hY1 : ∀ μ ∈ Y, ∑ i, μ i = 1)
    (hδ : 0 < sInf {d | ∃ μ ∈ Y, d = ∑ i, max (p i - μ i) 0}) :
    ∃ φ ∈ testBox, ∀ μ ∈ Y, 0 < gap p φ μ := by
  have hzero : (fun _ : ι => (0 : ℝ)) ∈ testBox := by
    intro i _
    simp [testBox]
  have hgap_bdd : ∀ φ ∈ testBox, ∀ μ ∈ Y, |gap p φ μ| ≤ 1 :=
    fun φ hφ μ hμ => gap_abs_le_one hp0 hp1 (hY0 μ hμ) (hY1 μ hμ) hφ
  have htv : ∀ μ ∈ Y,
      sSup {g | ∃ φ ∈ testBox, g = gap p φ μ} = ∑ i, max (p i - μ i) 0 := by
    intro μ hμ
    apply le_antisymm
    · refine csSup_le ⟨gap p (fun _ => 0) μ, fun _ => 0, hzero, rfl⟩ ?_
      intro g hg
      rcases hg with ⟨φ, hφ, rfl⟩
      exact gap_le_posPart p φ μ hφ
    · obtain ⟨φ, hφ, hφeq⟩ := exists_gap_eq_posPart p μ
      refine le_csSup ⟨1, ?_⟩ ⟨φ, hφ, hφeq.symm⟩
      intro g hg
      rcases hg with ⟨ψ, hψ, rfl⟩
      exact (abs_le.mp (hgap_bdd ψ hψ μ hμ)).2
  have hneg_inf : ∀ μ ∈ Y,
      sInf {g | ∃ φ ∈ testBox, -gap p φ μ = g} = -∑ i, max (p i - μ i) 0 := by
    intro μ hμ
    let U : Set ℝ := {u | ∃ φ ∈ testBox, u = gap p φ μ}
    have hU : sSup U = ∑ i, max (p i - μ i) 0 := htv μ hμ
    have hUne : U.Nonempty := ⟨gap p (fun _ => 0) μ, fun _ => 0, hzero, rfl⟩
    have hUbdd : BddAbove U := ⟨1, by
      intro u hu
      rcases hu with ⟨φ, hφ, rfl⟩
      exact (abs_le.mp (hgap_bdd φ hφ μ hμ)).2⟩
    have himg : {g | ∃ φ ∈ testBox, -gap p φ μ = g} = -U := by
      ext g
      simp only [Set.mem_neg, U, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        exact ⟨φ, hφ, by ring⟩
      · rintro ⟨φ, hφ, hg⟩
        exact ⟨φ, hφ, by linarith⟩
    rw [himg, Real.sInf_neg, hU]
  have hneg_sup : ∀ φ ∈ testBox,
      sSup {g | ∃ μ ∈ Y, -gap p φ μ = g} = -sInf {u | ∃ μ ∈ Y, u = gap p φ μ} := by
    intro φ hφ
    let U : Set ℝ := {u | ∃ μ ∈ Y, u = gap p φ μ}
    have hUne : U.Nonempty := ⟨gap p φ hYne.choose, hYne.choose, hYne.choose_spec, rfl⟩
    have hUbdd : BddBelow U := ⟨-1, by
      intro u hu
      rcases hu with ⟨μ, hμ, rfl⟩
      exact (abs_le.mp (hgap_bdd φ hφ μ hμ)).1⟩
    have himg : {g | ∃ μ ∈ Y, -gap p φ μ = g} = -U := by
      ext g
      simp only [Set.mem_neg, U, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        exact ⟨μ, hμ, by ring⟩
      · rintro ⟨μ, hμ, hg⟩
        exact ⟨μ, hμ, by linarith⟩
    rw [himg, Real.sSup_neg]
  have hmin := finite_sion_minimax p hYne hYconv hp0 hp1 hY0 hY1
  let worst : (ι → ℝ) → ℝ := fun φ => sInf {u | ∃ μ ∈ Y, u = gap p φ μ}
  have hworst_bdd : ∀ φ ∈ testBox, BddBelow {u | ∃ μ ∈ Y, u = gap p φ μ} := by
    intro φ hφ
    exact ⟨-1, by
      intro u hu
      rcases hu with ⟨μ, hμ, rfl⟩
      exact (abs_le.mp (hgap_bdd φ hφ μ hμ)).1⟩
  have hleft : sInf {t | ∃ φ ∈ testBox, t = sSup {g | ∃ μ ∈ Y, -gap p φ μ = g}} =
      -sSup {t | ∃ φ ∈ testBox, t = worst φ} := by
    have hset : {t | ∃ φ ∈ testBox, t = sSup {g | ∃ μ ∈ Y, -gap p φ μ = g}} =
        -{t | ∃ φ ∈ testBox, t = worst φ} := by
      ext t
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        simp only [Set.mem_neg, Set.mem_ofPred_eq]
        refine ⟨φ, hφ, ?_⟩
        rw [hneg_sup φ hφ]
        ring
      · intro ht
        simp only [Set.mem_neg, Set.mem_ofPred_eq] at ht
        rcases ht with ⟨φ, hφ, ht⟩
        refine ⟨φ, hφ, ?_⟩
        rw [hneg_sup φ hφ]
        linarith
    rw [hset, Real.sInf_neg]
  have hright : sSup {t | ∃ μ ∈ Y, t = sInf {g | ∃ φ ∈ testBox, -gap p φ μ = g}} =
      -sInf {d | ∃ μ ∈ Y, d = ∑ i, max (p i - μ i) 0} := by
    have hset : {t | ∃ μ ∈ Y, t = sInf {g | ∃ φ ∈ testBox, -gap p φ μ = g}} =
        -{d | ∃ μ ∈ Y, d = ∑ i, max (p i - μ i) 0} := by
      ext t
      constructor
      · rintro ⟨μ, hμ, rfl⟩
        simp only [Set.mem_neg, Set.mem_ofPred_eq]
        refine ⟨μ, hμ, ?_⟩
        rw [hneg_inf μ hμ]
        ring
      · intro ht
        simp only [Set.mem_neg, Set.mem_ofPred_eq] at ht
        rcases ht with ⟨μ, hμ, ht⟩
        refine ⟨μ, hμ, ?_⟩
        rw [hneg_inf μ hμ]
        linarith
    rw [hset, Real.sSup_neg]
  have hcommon : sSup {t | ∃ φ ∈ testBox, t = worst φ} =
      sInf {d | ∃ μ ∈ Y, d = ∑ i, max (p i - μ i) 0} := by
    have := hmin
    rw [hleft, hright] at this
    linarith
  have hWne : {t | ∃ φ ∈ testBox, t = worst φ}.Nonempty :=
    ⟨worst (fun _ => 0), fun _ => 0, hzero, rfl⟩
  have hpos : 0 < sSup {t | ∃ φ ∈ testBox, t = worst φ} := by
    rwa [hcommon]
  obtain ⟨w, hw, hwpos⟩ := exists_lt_of_lt_csSup hWne hpos
  rcases hw with ⟨φ, hφ, rfl⟩
  refine ⟨φ, hφ, ?_⟩
  intro μ hμ
  have hmem : gap p φ μ ∈ {u | ∃ ν ∈ Y, u = gap p φ ν} := ⟨μ, hμ, rfl⟩
  have := csInf_le (hworst_bdd φ hφ) hmem
  exact hwpos.trans_le this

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

/-! ### Euclidean projection on a finite sample space

Theorem 1 separates a probability vector from a closed convex set by projecting
in the Euclidean norm and folding the displacement into a `[0,1]`-valued test.
-/

/-- Probability vectors on a finite set. -/
def probabilitySimplex : Set (EuclideanSpace ℝ ι) :=
  {P | (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1}

theorem probabilitySimplex_isCompact : IsCompact (probabilitySimplex : Set (EuclideanSpace ℝ ι)) := by
  have hcoord : ∀ i, Continuous fun P : EuclideanSpace ℝ ι => P i :=
    fun i => (EuclideanSpace.proj i).continuous
  have hsum : Continuous fun P : EuclideanSpace ℝ ι => ∑ i, P i := by fun_prop
  have hclosedEq : IsClosed {P : EuclideanSpace ℝ ι | ∑ i, P i = 1} :=
    isClosed_eq hsum continuous_const
  have hclosedNonneg : IsClosed {P : EuclideanSpace ℝ ι | ∀ i, 0 ≤ P i} := by
    rw [show {P : EuclideanSpace ℝ ι | ∀ i, 0 ≤ P i} = ⋂ i, {P | 0 ≤ P i} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hcoord i)
  have hclosed : IsClosed (probabilitySimplex : Set (EuclideanSpace ℝ ι)) := by
    have hEq : (probabilitySimplex : Set (EuclideanSpace ℝ ι)) =
        {P : EuclideanSpace ℝ ι | ∀ i, 0 ≤ P i} ∩ {P | ∑ i, P i = 1} := by
      ext P
      simp [probabilitySimplex]
    rw [hEq]
    exact hclosedNonneg.inter hclosedEq
  have hsubset : probabilitySimplex ⊆ Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
    intro P hP
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle1 : ∀ i, P i ≤ 1 := by
      intro i
      have hle := Finset.single_le_sum (fun j _ => hP.1 j) (Finset.mem_univ i)
      simpa [hP.2] using hle
    have hsq : ‖P‖ ^ 2 = ∑ i, P i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [RCLike.inner_apply]
    have hterm : ∀ i, P i ^ 2 ≤ P i := by
      intro i
      nlinarith [hP.1 i, hle1 i]
    have hsumsq : ∑ i, P i ^ 2 ≤ ∑ i, P i := Finset.sum_le_sum fun i _ => hterm i
    have : ‖P‖ ^ 2 ≤ 1 := by simpa [hsq, hP.2] using hsumsq
    nlinarith [norm_nonneg P]
  have hbounded : Bornology.IsBounded (probabilitySimplex : Set (EuclideanSpace ℝ ι)) :=
    Metric.isBounded_closedBall.subset hsubset
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

/-- The nearest point of a nonempty closed convex set separates `P` from that set. -/
theorem euclidean_projection_gap {C : Set (EuclideanSpace ℝ ι)}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hCsub : C ⊆ probabilitySimplex) (P : EuclideanSpace ℝ ι) (hP : P ∈ probabilitySimplex)
    (hPout : P ∉ C) [Nonempty ι] :
    ∃ ψ : ι → ℝ, (∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1) ∧ ∀ Q ∈ C,
      0 < ∑ i, ψ i * (P i - Q i) := by
  have hcomplete : IsComplete C := hCclosed.isComplete
  obtain ⟨q, hq, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hCne hcomplete hCconv P
  have hsep : ∀ Q ∈ C, inner ℝ (P - q) (Q - q) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hCconv hq).1 hmin
  have hpos : 0 < ‖P - q‖ := by
    have hne : P - q ≠ 0 := by
      intro h0
      exact hPout (by simpa [sub_eq_zero.mp h0] using hq)
    exact norm_pos_iff.mpr hne
  have hinner : ∀ Q ∈ C, ‖P - q‖ ^ 2 ≤ inner ℝ (P - q) (P - Q) := by
    intro Q hQ
    have hsub : P - Q = (P - q) - (Q - q) := by abel
    rw [hsub, inner_sub_right]
    have hself : inner ℝ (P - q) (P - q) = ‖P - q‖ ^ 2 := real_inner_self_eq_norm_sq _
    linarith [hsep Q hQ, hself]
  let a : ι → ℝ := fun i => (P - q) i
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  have hmle : ∀ i, m ≤ a i := fun i => Finset.inf'_le a (Finset.mem_univ i)
  have hleM : ∀ i, a i ≤ M := fun i => Finset.le_sup' a (Finset.mem_univ i)
  have hmM : m < M := by
    by_contra hge
    have hEq : M ≤ m := le_of_not_gt hge
    have hconst : ∀ i, a i = m := by
      intro i
      exact le_antisymm (le_trans (hleM i) hEq) (hmle i)
    have hsum0 : ∑ i, (P i - q i) = 0 := by
      rw [Finset.sum_sub_distrib, hP.2, (hCsub hq).2, sub_self]
    have hdot : inner ℝ (P - q) (P - q) = ∑ i, a i * a i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply]
      simp [a, mul_comm]
    have hzero : inner ℝ (P - q) (P - q) = 0 := by
      rw [hdot]
      have : ∀ i, a i * a i = m * a i := by
        intro i
        rw [hconst i]
      simp only [this, ← Finset.mul_sum]
      have : ∑ i, a i = ∑ i, (P i - q i) := by simp [a]
      rw [this, hsum0]
      ring
    rw [real_inner_self_eq_norm_sq] at hzero
    nlinarith [hpos, sq_nonneg ‖P - q‖]
  let ψ : ι → ℝ := fun i => (a i - m) / (M - m)
  have hψ : ∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1 := by
    intro i
    have hden : 0 < M - m := by linarith
    constructor
    · exact div_nonneg (by linarith [hmle i]) hden.le
    · rw [div_le_one hden]
      linarith [hleM i]
  refine ⟨ψ, hψ, ?_⟩
  intro Q hQ
  have hgap : ∑ i, ψ i * (P i - Q i) = inner ℝ (P - q) (P - Q) / (M - m) := by
    have hden : M - m ≠ 0 := by linarith
    have hsumPQ : ∑ i, (P i - Q i) = 0 := by
      rw [Finset.sum_sub_distrib, hP.2, (hCsub hQ).2, sub_self]
    have hdot : inner ℝ (P - q) (P - Q) = ∑ i, a i * (P i - Q i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply]
      simp [a, mul_comm]
    have hψsum : ∑ i, ψ i * (P i - Q i) =
        (∑ i, a i * (P i - Q i) - m * ∑ i, (P i - Q i)) / (M - m) := by
      simp only [ψ]
      have : ∀ i, (a i - m) / (M - m) * (P i - Q i) =
          (a i * (P i - Q i) - m * (P i - Q i)) / (M - m) := fun i => by
        field_simp [hden]
      simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hψsum, hsumPQ, hdot]
    simp
  have hden : 0 < M - m := by linarith
  have hnum : 0 < inner ℝ (P - q) (P - Q) := by
    have hsq : 0 < ‖P - q‖ ^ 2 := by nlinarith [hpos]
    exact lt_of_lt_of_le hsq (hinner Q hQ)
  rw [hgap]
  exact div_pos hnum hden

/-- A null value `t ≤ γ` and an alternative value `e > γ` pad to level `α` with power above `α`. -/
theorem pad_scalar (α γ e t : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 ≤ γ) (hγe : γ < e)
    (ht0 : 0 ≤ t) (htγ : t ≤ γ) :
    (γ ≤ α →
        (1 - (α - γ) / (1 - γ)) * t + (α - γ) / (1 - γ) ≤ α ∧
          α < (1 - (α - γ) / (1 - γ)) * e + (α - γ) / (1 - γ)) ∧
      (α < γ → (α / γ) * t ≤ α ∧ α < (α / γ) * e) := by
  constructor
  · intro hγα
    have hnull : (1 - (α - γ) / (1 - γ)) * γ + (α - γ) / (1 - γ) = α :=
      inflate_null_real (by linarith : γ < 1)
    have hcoef : 0 ≤ 1 - (α - γ) / (1 - γ) := by
      have : (α - γ) / (1 - γ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    constructor
    · have : (1 - (α - γ) / (1 - γ)) * t ≤ (1 - (α - γ) / (1 - γ)) * γ :=
        mul_le_mul_of_nonneg_left htγ hcoef
      linarith
    · exact inflate_strict_real hα1 hγα hγe
  · intro hγα
    have hγpos : 0 < γ := lt_of_lt_of_le hα0 hγα.le
    constructor
    · have : (α / γ) * t ≤ (α / γ) * γ :=
        mul_le_mul_of_nonneg_left htγ (div_nonneg hα0.le hγpos.le)
      have hcancel : (α / γ) * γ = α := by field_simp
      linarith
    · exact dilute_strict_real hα0 hγpos hγe

/-! ### Lipschitz bound for a test, on a general measurable space -/

def testGaps {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) : Set ℝ :=
  {t | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
    Integrable φ P ∧ Integrable φ Q ∧ t = ∫ x, φ x ∂P - ∫ x, φ x ∂Q}

noncomputable def dTest {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) : ℝ :=
  sSup (testGaps P Q)

lemma integral_test_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ : ∀ x, φ x ≤ 1) (hint : Integrable φ μ) :
    ∫ x, φ x ∂μ ≤ 1 := by
  have hone : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by
    simp [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  exact le_trans (integral_mono hint (integrable_const 1) fun x => hφ x) (le_of_eq hone)

theorem test_gap_le_dTest {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ : Ω → ℝ}
    (hmeas : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hiP : Integrable φ P) (hiQ : Integrable φ Q) :
    ∫ x, φ x ∂P - ∫ x, φ x ∂Q ≤ dTest P Q := by
  have hmem : ∫ x, φ x ∂P - ∫ x, φ x ∂Q ∈ testGaps P Q :=
    ⟨φ, hmeas, h0, h1, hiP, hiQ, rfl⟩
  have hbdd : BddAbove (testGaps P Q) := by
    refine ⟨1, ?_⟩
    intro t ht
    rcases ht with ⟨ψ, _, hψ0, hψ1, hiψP, hiψQ, rfl⟩
    have hP : ∫ x, ψ x ∂P ≤ 1 := integral_test_le_one P hψ1 hiψP
    have hQ : 0 ≤ ∫ x, ψ x ∂Q := integral_nonneg hψ0
    linarith
  exact le_csSup hbdd hmem

/-- `|E_P φ - E_Q φ| ≤ d(P,Q)` for a `[0,1]`-valued test of two probability laws. -/
theorem abs_test_gap_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ : Ω → ℝ}
    (hmeas : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (hiP : Integrable φ P) (hiQ : Integrable φ Q) :
    |∫ x, φ x ∂P - ∫ x, φ x ∂Q| ≤ dTest P Q := by
  have hpos := test_gap_le_dTest P Q hmeas h0 h1 hiP hiQ
  have hmeas' : Measurable fun x => 1 - φ x := hmeas.const_sub 1
  have h0' : ∀ x, 0 ≤ 1 - φ x := fun x => by linarith [h1 x]
  have h1' : ∀ x, 1 - φ x ≤ 1 := fun x => by linarith [h0 x]
  have hiP' : Integrable (fun x => 1 - φ x) P := (integrable_const 1).sub hiP
  have hiQ' : Integrable (fun x => 1 - φ x) Q := (integrable_const 1).sub hiQ
  have hneg := test_gap_le_dTest P Q hmeas' h0' h1' hiP' hiQ'
  have honeP : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by
    simp [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  have honeQ : ∫ _ : Ω, (1 : ℝ) ∂Q = 1 := by
    simp [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  have hsubP : ∫ x, (1 - φ x) ∂P = 1 - ∫ x, φ x ∂P := by
    rw [show (∫ x, (1 - φ x) ∂P) = ∫ x, (fun _ => (1 : ℝ)) x - φ x ∂P by rfl,
      integral_sub (integrable_const 1) hiP, honeP]
  have hsubQ : ∫ x, (1 - φ x) ∂Q = 1 - ∫ x, φ x ∂Q := by
    rw [show (∫ x, (1 - φ x) ∂Q) = ∫ x, (fun _ => (1 : ℝ)) x - φ x ∂Q by rfl,
      integral_sub (integrable_const 1) hiQ, honeQ]
  rw [hsubP, hsubQ] at hneg
  have habs : |∫ x, φ x ∂P - ∫ x, φ x ∂Q| =
      max (∫ x, φ x ∂P - ∫ x, φ x ∂Q) (∫ x, φ x ∂Q - ∫ x, φ x ∂P) := by
    rw [abs_eq_max_neg, neg_sub]
  rw [habs]
  exact max_le hpos (by linarith)

/-- The indicator of `{L ≤ t}` separates a distribution-function margin from the opposite strict inequality. -/
theorem cdf_margin_indicator_gap {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (L : Ω → ℝ) (hL : Measurable L) {τ δ t : ℝ} (hδ : 0 < δ)
    (hP : P.real (L ⁻¹' Iic t) ≤ τ - δ) (hQ : τ < Q.real (L ⁻¹' Iic t)) :
    δ < dTest P Q := by
  let φ : Ω → ℝ := fun ω => if L ω ≤ t then (1 : ℝ) else 0
  have hset : MeasurableSet (L ⁻¹' Iic t) := hL measurableSet_Iic
  have hφ : φ = (L ⁻¹' Iic t).indicator (fun _ => (1 : ℝ)) := by
    ext ω
    by_cases h : L ω ≤ t <;> simp [φ, Set.indicator, h]
  have hmeas : Measurable φ := by
    rw [hφ]
    exact measurable_const.indicator hset
  have h0 : ∀ ω, 0 ≤ φ ω := by
    intro ω
    by_cases h : L ω ≤ t <;> simp [φ, h]
  have h1 : ∀ ω, φ ω ≤ 1 := by
    intro ω
    by_cases h : L ω ≤ t <;> simp [φ, h]
  have hintP : Integrable φ P :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have h0ω := h0 ω
        have h1ω := h1 ω
        simp only [Real.norm_eq_abs, abs_of_nonneg h0ω]
        exact h1ω)
  have hintQ : Integrable φ Q :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have h0ω := h0 ω
        have h1ω := h1 ω
        simp only [Real.norm_eq_abs, abs_of_nonneg h0ω]
        exact h1ω)
  have hφP : ∫ ω, φ ω ∂P = P.real (L ⁻¹' Iic t) := by
    rw [hφ, integral_indicator_const (1 : ℝ) hset]
    simp [measureReal_def]
  have hφQ : ∫ ω, φ ω ∂Q = Q.real (L ⁻¹' Iic t) := by
    rw [hφ, integral_indicator_const (1 : ℝ) hset]
    simp [measureReal_def]
  have hgap : δ < |∫ ω, φ ω ∂P - ∫ ω, φ ω ∂Q| := by
    rw [hφP, hφQ, abs_sub_comm]
    have : δ < Q.real (L ⁻¹' Iic t) - P.real (L ⁻¹' Iic t) := by linarith
    rwa [abs_of_pos (lt_trans hδ this)]
  have hle := abs_test_gap_le P Q hmeas h0 h1 hintP hintQ
  linarith

/-- If the tested expectations approach within a vanishing Lipschitz bound, the limit stays below the null level. -/
theorem power_le_of_lipschitz_approx (eP α : ℝ) (e d : ℕ → ℝ)
    (hnull : ∀ n, e n ≤ α) (hgap : ∀ n, |eP - e n| ≤ d n)
    (hd : Tendsto d atTop (𝓝 0)) : eP ≤ α := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := (hd.eventually (eventually_lt_nhds hε)).exists
  have hclose : |eP - e N| ≤ d N := hgap N
  have hlt : d N < ε := hN
  have hupper : eP ≤ e N + d N := by
    have := abs_le.mp hclose
    linarith
  linarith [hnull N]

/-- A convex combination cannot raise a test expectation above the larger of the two. -/
theorem integral_mixture_le {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ ν : Measure Ω) (φ : Ω → ℝ) (hμ : Integrable φ μ) (hν : Integrable φ ν)
    (h1 : ∫ x, φ x ∂μ ≤ γ) (h2 : ∫ x, φ x ∂ν ≤ γ) :
    ∫ x, φ x ∂(ENNReal.ofReal (1 - lam) • μ + ENNReal.ofReal lam • ν) ≤ γ := by
  have hnonneg : 0 ≤ 1 - lam := by linarith
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hnonneg,
    ENNReal.toReal_ofReal hlam0, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- The same combination preserves a lower bound. -/
theorem integral_mixture_ge {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ ν : Measure Ω) (φ : Ω → ℝ) (hμ : Integrable φ μ) (hν : Integrable φ ν)
    (h1 : α ≤ ∫ x, φ x ∂μ) (h2 : α ≤ ∫ x, φ x ∂ν) :
    α ≤ ∫ x, φ x ∂(ENNReal.ofReal (1 - lam) • μ + ENNReal.ofReal lam • ν) := by
  have hnonneg : 0 ≤ 1 - lam := by linarith
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hnonneg,
    ENNReal.toReal_ofReal hlam0, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- If a mixture of two powers is at most `α`, then the smaller power is at most `α`. -/
theorem min_power_of_mixture (lam e1 e2 α : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (h : (1 - lam) * e1 + lam * e2 ≤ α) : min e1 e2 ≤ α := by
  by_contra hlt
  push_neg at hlt
  have h1 : α < e1 := (lt_min_iff.mp hlt).1
  have h2 : α < e2 := (lt_min_iff.mp hlt).2
  rcases eq_or_lt_of_le hlam1 with hlam | hlam
  · rw [hlam] at h
    simp at h
    linarith
  · rcases eq_or_lt_of_le hlam0 with hzero | hpos
    · rw [hzero.symm] at h
      simp at h
      linarith
    · have hsum : (1 - lam) * α + lam * α = α := by ring
      have hL : (1 - lam) * α < (1 - lam) * e1 :=
        mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1 - lam)
      have hR : lam * α < lam * e2 := mul_lt_mul_of_pos_left h2 hpos
      linarith

/-! ### The n-fold product of a contaminated law -/

noncomputable def mixMeasure {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (P H : Measure Ω) : Measure Ω :=
  ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • H

lemma mixMeasure_ge_scaled {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (P H : Measure Ω) : ENNReal.ofReal (1 - ε) • P ≤ mixMeasure ε P H := by
  rw [Measure.le_iff]
  intro s hs
  simp only [mixMeasure, add_apply]
  exact le_add_right le_rfl

lemma mixMeasure_isProbability {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (P H : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure H] :
    IsProbabilityMeasure (mixMeasure ε P H) := by
  refine isProbabilityMeasure_iff.mpr ?_
  simp only [mixMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]
  simp

lemma map_equiv_le_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (μ ν : Measure α) : μ.map e ≤ ν.map e ↔ μ ≤ ν := by
  constructor
  · intro h
    have hmap := Measure.map_mono h e.symm.measurable_toFun
    simpa [MeasurableEquiv.map_symm_map] using hmap
  · intro h
    exact Measure.map_mono h e.measurable_toFun

/-- Dropping every term of the product expansion except the all-`P` term leaves a smaller measure. -/
theorem mixture_pi_ge {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (P H : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure H] :
    ENNReal.ofReal ((1 - ε) ^ n) • Measure.pi (fun (_ : Fin n) => P) ≤
      Measure.pi (fun (_ : Fin n) => mixMeasure ε P H) := by
  induction n with
  | zero =>
      let x : Fin 0 → Ω := isEmptyElim
      rw [pow_zero, ENNReal.ofReal_one, one_smul,
        Measure.pi_of_empty (fun _ : Fin 0 => P) x,
        Measure.pi_of_empty (fun _ : Fin 0 => mixMeasure ε P H) x]
  | succ n ih =>
      haveI := mixMeasure_isProbability ε hε0 hε1 P H
      let Q := mixMeasure ε P H
      let e := MeasurableEquiv.piFinSuccAbove (fun (_ : Fin (n + 1)) => Ω) (0 : Fin (n + 1))
      have hpresP := measurePreserving_piFinSuccAbove (fun (_ : Fin (n + 1)) => P) 0
      have hpresQ := measurePreserving_piFinSuccAbove (fun (_ : Fin (n + 1)) => Q) 0
      have hscaled : ENNReal.ofReal (1 - ε) • P ≤ Q := mixMeasure_ge_scaled ε hε0 hε1 P H
      have hprod :
          (ENNReal.ofReal (1 - ε) • P).prod
              (ENNReal.ofReal ((1 - ε) ^ n) • Measure.pi (fun (_ : Fin n) => P)) ≤
            Q.prod (Measure.pi (fun (_ : Fin n) => Q)) :=
        Measure.prod_mono hscaled ih
      have hsmul :
          (ENNReal.ofReal (1 - ε) • P).prod
              (ENNReal.ofReal ((1 - ε) ^ n) • Measure.pi (fun (_ : Fin n) => P)) =
            ENNReal.ofReal ((1 - ε) ^ (n + 1)) •
              (P.prod (Measure.pi (fun (_ : Fin n) => P))) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm,
          ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hε1) n)]
        congr 1
      have hmap :
          (ENNReal.ofReal ((1 - ε) ^ (n + 1)) •
              Measure.pi (fun _ : Fin (n + 1) => P)).map e ≤
            (Measure.pi (fun _ : Fin (n + 1) => Q)).map e := by
        rw [← MeasurableEquiv.coe_toEquiv e,
          Measure.map_smul (ENNReal.ofReal ((1 - ε) ^ (n + 1)))
            e.measurable_toFun.aemeasurable,
          MeasurableEquiv.coe_toEquiv e, hpresP.map_eq, hpresQ.map_eq]
        simpa [← hsmul] using hprod
      exact (map_equiv_le_iff e _ _).1 hmap

/-- On each coordinate, `P` if the index lies in `t` and `H` otherwise. -/
def subsetMix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P H : Measure Ω) (t : Finset (Fin n)) : Fin n → Measure Ω :=
  fun i => if i ∈ t then P else H

lemma subsetMix_probability {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P H : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure H]
    (t : Finset (Fin n)) (i : Fin n) : IsProbabilityMeasure (subsetMix P H t i) := by
  classical
  dsimp [subsetMix]
  split_ifs <;> infer_instance

/-- The product of a two-point mixture is the sum, over subsets `t`, of the product that uses `P`
on `t` and `H` off `t`, with weight `(1-ε)^|t| ε^{n-|t|}`. -/
theorem mixture_pi_expand {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (P H : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure H] :
    Measure.pi (fun _ : Fin n => mixMeasure ε P H) =
      ∑ t : Finset (Fin n),
        ENNReal.ofReal ((1 - ε) ^ t.card * ε ^ (tᶜ : Finset (Fin n)).card) •
          Measure.pi (subsetMix P H t) := by
  classical
  haveI : IsProbabilityMeasure (mixMeasure ε P H) :=
    mixMeasure_isProbability ε hε0 hε1 P H
  refine Measure.pi_eq fun s hs => ?_
  have hQ (i : Fin n) :
      mixMeasure ε P H (s i) =
        ENNReal.ofReal (1 - ε) * P (s i) + ENNReal.ofReal ε * H (s i) := by
    simp only [mixMeasure, add_apply, smul_apply, smul_eq_mul]
  have hrect (t : Finset (Fin n)) :
      Measure.pi (subsetMix P H t) (univ.pi s) =
        (∏ i ∈ t, P (s i)) * ∏ i ∈ tᶜ, H (s i) := by
    haveI (i : Fin n) : IsProbabilityMeasure (subsetMix P H t i) :=
      subsetMix_probability P H t i
    rw [Measure.pi_pi, ← Finset.prod_mul_prod_compl t (fun i => subsetMix P H t i (s i))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [subsetMix, hi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ t := by simpa using hi
      simp [subsetMix, hnot]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [smul_apply, hrect, smul_eq_mul]
  have hcoeff (t : Finset (Fin n)) :
      ENNReal.ofReal ((1 - ε) ^ t.card * ε ^ (tᶜ : Finset (Fin n)).card) *
          ((∏ i ∈ t, P (s i)) * ∏ i ∈ tᶜ, H (s i)) =
        (∏ i ∈ t, ENNReal.ofReal (1 - ε) * P (s i)) *
          ∏ i ∈ tᶜ, ENNReal.ofReal ε * H (s i) := by
    set a : ENNReal := ENNReal.ofReal ((1 - ε) ^ t.card)
    set b : ENNReal := ENNReal.ofReal (ε ^ (tᶜ : Finset (Fin n)).card)
    set cprod : ENNReal := ∏ i ∈ t, P (s i)
    set dprod : ENNReal := ∏ i ∈ tᶜ, H (s i)
    have hP : ∏ i ∈ t, ENNReal.ofReal (1 - ε) * P (s i) = a * cprod := by
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hε1)]
    have hH : ∏ i ∈ tᶜ, ENNReal.ofReal ε * H (s i) = b * dprod := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← ENNReal.ofReal_pow hε0]
    rw [hP, hH, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hε1) _), mul_assoc,
      mul_left_comm b cprod, ← mul_assoc]
  simp_rw [hcoeff]
  rw [← Fintype.prod_add (fun i => ENNReal.ofReal (1 - ε) * P (s i))
      (fun i => ENNReal.ofReal ε * H (s i)),
    ← funext hQ]

/-- A nonnegative test of the sample loses at most the factor `(1-ε)^n` under contamination. -/
theorem nfold_integral_ge {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (P H : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure H]
    (φ : (Fin n → Ω) → ℝ) (hmeas : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    (1 - ε) ^ n * ∫ x, φ x ∂Measure.pi (fun _ : Fin n => P) ≤
      ∫ x, φ x ∂Measure.pi (fun _ : Fin n => mixMeasure ε P H) := by
  haveI := mixMeasure_isProbability ε hε0 hε1 P H
  have hpiP : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P)) := inferInstance
  have hpiQ : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => mixMeasure ε P H)) := inferInstance
  have hintQ : Integrable φ (Measure.pi (fun _ : Fin n => mixMeasure ε P H)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
        exact h1 x)
  have hmono := integral_mono_measure (mixture_pi_ge n ε hε0 hε1 P H)
    (ae_of_all _ h0) hintQ
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hε1) n),
    smul_eq_mul] at hmono
  exact hmono

/-- The scalar limit and the product bound give the contamination theorem. -/
theorem contamination_nfold {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ε : ℕ → ℝ)
    (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k < 1) (hlim : Tendsto ε atTop (𝓝 0))
    (P : Measure Ω) [IsProbabilityMeasure P] (H : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (H k)]
    (φ : (Fin n → Ω) → ℝ) (hmeas : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (α : ℝ) (hnull : ∀ k, ∫ x, φ x ∂Measure.pi (fun _ => mixMeasure (ε k) P (H k)) ≤ α) :
    ∫ x, φ x ∂Measure.pi (fun _ : Fin n => P) ≤ α := by
  have he : 0 ≤ ∫ x, φ x ∂Measure.pi (fun _ : Fin n => P) := integral_nonneg h0
  refine contamination_scalar (n := n) he hε0 hε1 hlim ?_
  intro k
  have hle := nfold_integral_ge n (ε k) (hε0 k) (le_of_lt (hε1 k)) P (H k) φ hmeas h0 h1
  exact le_trans hle (hnull k)

/-! ### Weak-star saddle on a dual ball -/

def dualBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (WeakDual ℝ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1

theorem dualBall_convex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Convex ℝ (dualBall E) := by
  intro φ hφ ψ hψ a b ha hb hab
  rw [dualBall, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hφ hψ ⊢
  rw [map_add, map_smul, map_smul]
  have hnorm : ‖a • WeakDual.toStrongDual φ + b • WeakDual.toStrongDual ψ‖ ≤
      a * ‖WeakDual.toStrongDual φ‖ + b * ‖WeakDual.toStrongDual ψ‖ := by
    calc ‖a • WeakDual.toStrongDual φ + b • WeakDual.toStrongDual ψ‖
        ≤ ‖a • WeakDual.toStrongDual φ‖ + ‖b • WeakDual.toStrongDual ψ‖ := norm_add_le _ _
      _ = |a| * ‖WeakDual.toStrongDual φ‖ + |b| * ‖WeakDual.toStrongDual ψ‖ := by
          simp [norm_smul]
      _ = a * ‖WeakDual.toStrongDual φ‖ + b * ‖WeakDual.toStrongDual ψ‖ := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have : a * ‖WeakDual.toStrongDual φ‖ + b * ‖WeakDual.toStrongDual ψ‖ ≤ 1 := by
    nlinarith [hφ, hψ, hab]
  exact le_trans hnorm this

theorem dualBall_isCompact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsCompact (dualBall E) :=
  WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1

theorem dualBall_nonempty (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (dualBall E).Nonempty :=
  ⟨0, by simp [dualBall, Metric.mem_closedBall]⟩

/-- Sion's theorem on the weak-star dual ball against a compact convex set of the predual.
Evaluation is weak-star continuous, and the ball is compact by Banach–Alaoglu. -/
theorem weakStar_saddle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) {Y : Set E} (hYne : Y.Nonempty) (hYconv : Convex ℝ Y) (hYcomp : IsCompact Y) :
    ∃ φ ∈ dualBall E, ∃ y ∈ Y, ∀ φ' ∈ dualBall E, ∀ y' ∈ Y,
      φ' (p - y) ≤ φ (p - y') := by
  let f : WeakDual ℝ E → E → ℝ := fun φ y => φ (y - p)
  have hconvEval : ∀ z : E, ConvexOn ℝ (dualBall E) fun φ : WeakDual ℝ E => φ z := by
    intro z
    refine ⟨dualBall_convex E, ?_⟩
    intro φ _ ψ _ a b _ _ _
    refine le_of_eq ?_
    beta_reduce
    have hadd : (a • φ + b • ψ) z = (a • φ) z + (b • ψ) z := rfl
    have hsmulφ : (a • φ) z = a * φ z := rfl
    have hsmulψ : (b • ψ) z = b * ψ z := rfl
    rw [hadd, hsmulφ, hsmulψ, smul_eq_mul, smul_eq_mul]
  have hfy : ∀ y ∈ Y, LowerSemicontinuousOn (fun φ => f φ y) (dualBall E) := by
    intro y _
    exact (WeakDual.eval_continuous (y - p)).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ y ∈ Y, QuasiconvexOn ℝ (dualBall E) fun φ => f φ y := by
    intro y _
    exact (hconvEval (y - p)).quasiconvexOn
  have hconc : ∀ φ : WeakDual ℝ E, ConcaveOn ℝ Y fun y => f φ y := by
    intro φ
    refine ⟨hYconv, ?_⟩
    intro y _ y' _ a b _ _ hab
    have hcomb : a • y + b • y' - p = a • (y - p) + b • (y' - p) := by
      calc a • y + b • y' - p
          = a • y + b • y' - (a + b) • p := by rw [hab, one_smul]
        _ = a • y + b • y' - (a • p + b • p) := by rw [add_smul]
        _ = (a • y - a • p) + (b • y' - b • p) := by abel
        _ = a • (y - p) + b • (y' - p) := by rw [← smul_sub, ← smul_sub]
    apply le_of_eq
    simp only [f, hcomb, map_add, map_smul, smul_eq_mul]
  have hfx : ∀ φ ∈ dualBall E, UpperSemicontinuousOn (fun y => f φ y) Y := by
    intro φ _
    have hcont : Continuous fun y : E => φ (y - p) := by
      have : (fun y : E => φ (y - p)) = fun y => WeakDual.toStrongDual φ (y - p) := by
        ext y; simp [WeakDual.toStrongDual_apply]
      rw [this]
      exact (WeakDual.toStrongDual φ).continuous.comp (continuous_id.sub continuous_const)
    exact hcont.continuousOn.upperSemicontinuousOn
  have hfx' : ∀ φ ∈ dualBall E, QuasiconcaveOn ℝ Y fun y => f φ y := by
    intro φ _
    exact (hconc φ).quasiconcaveOn
  obtain ⟨φ, hφ, y, hy, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn (f := f) (dualBall_nonempty E) (dualBall_convex E)
      (dualBall_isCompact E) hfy hfy' hYconv hYne hYcomp hfx hfx'
  refine ⟨φ, hφ, y, hy, ?_⟩
  intro φ' hφ' y' hy'
  have hraw := hsaddle φ' hφ' y' hy'
  -- `φ (y' - p) ≤ φ' (y - p)`
  have hneg : φ (y' - p) = -φ (p - y') := by
    rw [← WeakDual.toStrongDual_apply, ← WeakDual.toStrongDual_apply]
    simp [map_neg, neg_sub]
  have hneg' : φ' (y - p) = -φ' (p - y) := by
    rw [← WeakDual.toStrongDual_apply, ← WeakDual.toStrongDual_apply]
    simp [map_neg, neg_sub]
  linarith

/-- A positive dual-norm distance produces one functional with that gap against every point. -/
theorem weakStar_uniform_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) {Y : Set E} (hYne : Y.Nonempty) (hYconv : Convex ℝ Y) (hYcomp : IsCompact Y)
    (δ : ℝ) (hδ : ∀ y ∈ Y, δ ≤ ‖p - y‖) :
    ∃ φ ∈ dualBall E, ∀ y ∈ Y, δ ≤ φ (p - y) := by
  obtain ⟨φ, hφ, y, hy, hsaddle⟩ := weakStar_saddle p hYne hYconv hYcomp
  obtain ⟨g, hg, hgy⟩ := exists_dual_vector'' ℝ (p - y)
  let φ' : WeakDual ℝ E := StrongDual.toWeakDual g
  have hφ' : φ' ∈ dualBall E := by
    rw [dualBall, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual]
    simpa using hg
  refine ⟨φ, hφ, ?_⟩
  intro y' hy'
  have hpair : φ' (p - y) ≤ φ (p - y') := hsaddle φ' hφ' y' hy'
  have hval : φ' (p - y) = ‖p - y‖ := by
    simpa [φ', StrongDual.toWeakDual_apply] using hgy
  linarith [hδ y hy]

/-- The same uniform gap, with no compactness assumption on `Y`. The open ball of radius `δ`
about `p` is disjoint from `Y`, and the geometric Hahn–Banach theorem supplies the functional. -/
theorem weakStar_uniform_gap_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) {Y : Set E} (hYconv : Convex ℝ Y)
    (δ : ℝ) (hδ : ∀ y ∈ Y, δ ≤ ‖p - y‖) :
    ∃ φ ∈ dualBall E, ∀ y ∈ Y, δ ≤ φ (p - y) := by
  rcases le_or_gt δ 0 with hδ0 | hδpos
  · let φ0 : WeakDual ℝ E := StrongDual.toWeakDual 0
    refine ⟨φ0, ?_, fun y _ => ?_⟩
    · simp [φ0, dualBall, Metric.mem_closedBall]
    · rw [show φ0 (p - y) = (0 : StrongDual ℝ E) (p - y) from
        StrongDual.toWeakDual_apply 0 (p - y), ContinuousLinearMap.zero_apply]
      exact hδ0
  let B := Metric.ball p δ
  have hBconv : Convex ℝ B := convex_ball _ _
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hdisj : Disjoint B Y := by
    refine Set.disjoint_left.mpr ?_
    intro z hzB hzY
    have hlt : ‖p - z‖ < δ := by
      simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_ball.mp hzB)
    exact (not_le_of_gt hlt) (hδ z hzY)
  obtain ⟨f, u, hfB, hfY⟩ :=
    geometric_hahn_banach_open hBconv hBopen hYconv hdisj
  have hpB : p ∈ B := Metric.mem_ball_self hδpos
  have hgap : 0 < u - f p := by linarith [hfB p hpB]
  have hnorm : ‖f‖ ≤ (u - f p) / δ := by
    refine ContinuousLinearMap.opNorm_le_bound f (div_nonneg hgap.le hδpos.le) fun x => ?_
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := η * δ / (u - f p)
    have hε : 0 < ε := by positivity
    by_cases hx0 : x = 0
    · simp [hx0, hη.le]
    · have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      set v : E := (δ / (‖x‖ + ε)) • x
      have hden : 0 < ‖x‖ + ε := by positivity
      have hcoef : 0 < δ / (‖x‖ + ε) := div_pos hδpos hden
      have hvlt : ‖v‖ < δ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef, div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [norm_pos_iff.mpr hx0]
      have hplus : p + v ∈ B := by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa using hvlt
      have hminus : p - v ∈ B := by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [norm_neg] using hvlt
      have hfv : f v = (δ / (‖x‖ + ε)) * f x := by simp [v]
      have habs : |f v| < u - f p := by
        have h1 : f p + f v < u := by simpa [map_add] using hfB _ hplus
        have h2 : f p - f v < u := by simpa [map_sub] using hfB _ hminus
        rw [abs_lt]
        constructor <;> linarith
      have hmul : (δ / (‖x‖ + ε)) * ‖f x‖ < u - f p := by
        calc (δ / (‖x‖ + ε)) * ‖f x‖
            = |(δ / (‖x‖ + ε)) * f x| := by
              rw [abs_mul, abs_of_pos hcoef, Real.norm_eq_abs]
          _ = |f v| := by rw [← hfv]
          _ < u - f p := habs
      have hlin : ‖f x‖ * δ < (u - f p) * (‖x‖ + ε) := by
        have hmul' := mul_lt_mul_of_pos_right hmul hden
        have hl : (δ / (‖x‖ + ε)) * ‖f x‖ * (‖x‖ + ε) = ‖f x‖ * δ := by
          field_simp
        rwa [hl] at hmul'
      have hlt : ‖f x‖ < (u - f p) / δ * ‖x‖ + η := by
        have hdiv : ‖f x‖ < (u - f p) * (‖x‖ + ε) / δ := (lt_div_iff₀ hδpos).mpr hlin
        have hsplit : (u - f p) * (‖x‖ + ε) / δ =
            (u - f p) / δ * ‖x‖ + (u - f p) / δ * ε := by ring
        have hηeq : (u - f p) / δ * ε = η := by
          rw [show ε = η * δ / (u - f p) from rfl]
          field_simp [hgap.ne', hδpos.ne']
        linarith
      exact hlt.le
  let c : ℝ := δ / (u - f p)
  have hc : 0 < c := div_pos hδpos hgap
  let g : StrongDual ℝ E := c • (-f)
  have hg : ‖g‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_neg]
    calc c * ‖f‖ ≤ c * ((u - f p) / δ) := mul_le_mul_of_nonneg_left hnorm hc.le
      _ = 1 := by
        calc c * ((u - f p) / δ) = δ / (u - f p) * ((u - f p) / δ) := rfl
          _ = δ / δ := div_mul_div_cancel₀ (ne_of_gt hgap)
          _ = 1 := div_self hδpos.ne'
  let φ : WeakDual ℝ E := StrongDual.toWeakDual g
  refine ⟨φ, ?_, ?_⟩
  · rw [dualBall, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual]
    simpa using hg
  · intro y hy
    have hyu : u ≤ f y := hfY y hy
    have hval : g (p - y) = c * (f y - f p) := by
      simp only [g, smul_apply, ContinuousLinearMap.neg_apply, map_sub]
      ring
    have hge : δ ≤ c * (f y - f p) := by
      have hbase : u - f p ≤ f y - f p := by linarith
      calc δ = c * (u - f p) := (div_mul_cancel₀ _ (ne_of_gt hgap)).symm
        _ ≤ c * (f y - f p) := mul_le_mul_of_nonneg_left hbase hc.le
    simpa [φ, StrongDual.toWeakDual_apply, hval] using hge

/-- The norm distance to a set and to its closure have the same infimum. -/
theorem norm_inf_closure {E : Type*} [NormedAddCommGroup E] (p : E) (S : Set E)
    (hne : S.Nonempty) :
    sInf ((fun y => ‖p - y‖) '' closure S) = sInf ((fun y => ‖p - y‖) '' S) := by
  let f : E → ℝ := fun y => ‖p - y‖
  have hbdd : BddBelow (f '' closure S) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  have hbddS : BddBelow (f '' S) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  have hsubset : f '' S ⊆ f '' closure S := image_mono subset_closure
  have hle : sInf (f '' closure S) ≤ sInf (f '' S) :=
    csInf_le_csInf hbdd (hne.image f) hsubset
  have hge : sInf (f '' S) ≤ sInf (f '' closure S) := by
    refine le_csInf ((hne.mono subset_closure).image f) ?_
    intro t ht
    rcases ht with ⟨z, hz, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hyS, hyd⟩ := Metric.mem_closure_iff.mp hz ε hε
    have hfy : sInf (f '' S) ≤ f y := csInf_le hbddS ⟨y, hyS, rfl⟩
    have hlip : |‖p - y‖ - ‖p - z‖| ≤ ‖z - y‖ := by
      calc |‖p - y‖ - ‖p - z‖| ≤ ‖(p - y) - (p - z)‖ := abs_norm_sub_norm_le _ _
        _ = ‖z - y‖ := by rw [sub_sub_sub_cancel_left]
    have hdist : ‖z - y‖ < ε := by simpa [dist_eq_norm] using hyd
    have hupper : ‖p - y‖ ≤ ‖p - z‖ + ‖z - y‖ := by
      have := (abs_le.mp hlip).2
      linarith
    linarith
  linarith

/-! ### Countable dominating measure -/

noncomputable def countableDominating {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : ℕ → Measure Ω) : Measure Ω :=
  Measure.sum (fun n => ENNReal.ofReal ((1 / 2) ^ (n + 1)) • Q n) + ENNReal.ofReal (1 / 2) • P

theorem countableDominating_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : ℕ → Measure Ω) (n : ℕ) :
    P ≪ countableDominating P Q ∧ Q n ≪ countableDominating P Q := by
  have hPsmul : ENNReal.ofReal (1 / 2) • P ≤ countableDominating P Q := by
    rw [Measure.le_iff]
    intro s hs
    simp only [countableDominating, add_apply]
    exact le_add_left le_rfl
  have hQterm : ENNReal.ofReal ((1 / 2) ^ (n + 1)) • Q n ≤ countableDominating P Q := by
    rw [Measure.le_iff]
    intro s hs
    simp only [countableDominating, add_apply, Measure.sum_apply _ hs]
    refine le_trans ?_ (le_add_right le_rfl)
    exact le_tsum (fun i => (ENNReal.ofReal ((1 / 2) ^ (i + 1)) • Q i) s) n
  have hPeq : P = ENNReal.ofReal 2 • (ENNReal.ofReal (1 / 2) • P) := by
    rw [smul_smul, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hQeq : Q n = ENNReal.ofReal (2 ^ (n + 1)) •
      (ENNReal.ofReal ((1 / 2) ^ (n + 1)) • Q n) := by
    rw [smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (2 : ℝ) ^ (n + 1) * ((1 / 2) ^ (n + 1)) = 1 := by
      rw [← mul_pow]
      norm_num
    simpa using this.symm
  constructor
  · conv_lhs => rw [hPeq]
    exact Measure.absolutelyContinuous_of_le_smul (by
      rw [Measure.le_iff]
      intro s hs
      simp only [smul_apply, smul_eq_mul]
      have hbase := (Measure.le_iff.mp hPsmul) s hs
      simp only [smul_apply, smul_eq_mul] at hbase
      exact mul_le_mul_of_nonneg_left hbase (zero_le : 0 ≤ ENNReal.ofReal 2))
  · conv_lhs => rw [hQeq]
    exact Measure.absolutelyContinuous_of_le_smul (by
      rw [Measure.le_iff]
      intro s hs
      simp only [smul_apply, smul_eq_mul]
      have hbase := (Measure.le_iff.mp hQterm) s hs
      simp only [smul_apply, smul_eq_mul] at hbase
      exact mul_le_mul_of_nonneg_left hbase
        (zero_le : 0 ≤ ENNReal.ofReal (2 ^ (n + 1))))

/-! ### Variance of a contaminated selection, as a pushforward measure -/

theorem mixture_variance_push {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    (hZ1 : Integrable Z P) (hZ2 : Integrable (fun ω => Z ω ^ 2) P)
    (ε a : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ν := ENNReal.ofReal (1 - ε) • P.map Z + ENNReal.ofReal ε • Measure.dirac a
    ∫ x, x ^ 2 ∂ν - (∫ x, x ∂ν) ^ 2 =
      (1 - ε) * ((∫ ω, Z ω ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2) +
        ε * (1 - ε) * (a - ∫ ω, Z ω ∂P) ^ 2 := by
  intro ν
  have h1nonneg : 0 ≤ 1 - ε := by linarith
  have hId : AEStronglyMeasurable (fun x : ℝ => x) (P.map Z) := aestronglyMeasurable_id
  have hSq : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (P.map Z) :=
    (continuous_pow 2).aestronglyMeasurable
  have hmap1 : ∫ x, x ∂P.map Z = ∫ ω, Z ω ∂P :=
    (integral_map hZ.aemeasurable hId).trans (by simp)
  have hmap2 : ∫ x, x ^ 2 ∂P.map Z = ∫ ω, Z ω ^ 2 ∂P :=
    (integral_map hZ.aemeasurable hSq).trans (by simp)
  have hintId : Integrable (fun x : ℝ => x) (P.map Z) := by
    rw [integrable_map_measure hId hZ.aemeasurable]
    convert hZ1 using 1
    rfl
  have hintSq : Integrable (fun x : ℝ => x ^ 2) (P.map Z) := by
    rw [integrable_map_measure hSq hZ.aemeasurable]
    convert hZ2 using 1
    funext x
    rfl
  have hintDir : Integrable (fun x : ℝ => x) (Measure.dirac a) :=
    integrable_dirac (by finiteness)
  have hintDir2 : Integrable (fun x : ℝ => x ^ 2) (Measure.dirac a) :=
    integrable_dirac (by finiteness)
  set μ := ∫ ω, Z ω ∂P
  set sec := ∫ ω, Z ω ^ 2 ∂P
  have hmean : ∫ x, x ∂ν = (1 - ε) * μ + ε * a := by
    rw [integral_add_measure (hintId.smul_measure ENNReal.ofReal_ne_top)
        (hintDir.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal h1nonneg, ENNReal.toReal_ofReal hε0, hmap1, smul_eq_mul, smul_eq_mul]
  have hsecond : ∫ x, x ^ 2 ∂ν = (1 - ε) * sec + ε * a ^ 2 := by
    rw [integral_add_measure (hintSq.smul_measure ENNReal.ofReal_ne_top)
        (hintDir2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal h1nonneg, ENNReal.toReal_ofReal hε0, hmap2, smul_eq_mul, smul_eq_mul]
  have hid := mixture_variance_identity ε μ a (sec - μ ^ 2)
  have hmul : (1 - ε) * sec = (1 - ε) * (sec - μ ^ 2) + (1 - ε) * μ ^ 2 := by ring
  calc ∫ x, x ^ 2 ∂ν - (∫ x, x ∂ν) ^ 2
      = (1 - ε) * sec + ε * a ^ 2 - ((1 - ε) * μ + ε * a) ^ 2 := by rw [hsecond, hmean]
    _ = (1 - ε) * (sec - μ ^ 2) + (1 - ε) * μ ^ 2 + ε * a ^ 2 -
          ((1 - ε) * μ + ε * a) ^ 2 := by rw [hmul]
    _ = (1 - ε) * ((sec - μ ^ 2) + μ ^ 2) + ε * a ^ 2 -
          ((1 - ε) * μ + ε * a) ^ 2 := by ring
    _ = (1 - ε) * (sec - μ ^ 2) + ε * (1 - ε) * (a - μ) ^ 2 := hid

/-- The expectation of `(J - I + 1) / 2` under an arbitrary joint law. -/
theorem indicator_fold_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {I J : Ω → ℝ} (hI : Integrable I μ) (hJ : Integrable J μ) :
    ∫ x, (J x - I x + 1) / 2 ∂μ =
      (1 + (∫ x, J x ∂μ) - ∫ x, I x ∂μ) / 2 := by
  have hfun : (fun x => (J x - I x + 1) / 2) =
      fun x => (1 / 2) * ((J x - I x) + 1) := by
    ext x; ring
  have hsplit : (fun x => J x - I x) = J - I := by
    ext x; simp [Pi.sub_apply]
  have hplus : (fun x => (J x - I x) + 1) = (J - I) + fun _ => (1 : ℝ) := by
    rw [← hsplit]
    ext x; simp [Pi.add_apply]
  rw [hfun, integral_const_mul, hplus, integral_add' (hJ.sub hI) (integrable_const 1),
    integral_sub' hJ hI]
  have hone : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by
    simp [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  rw [hone]
  ring

/-- A product-law contamination of `(0, 1/2)` keeps both success probabilities in the stated rectangle. -/
theorem contaminated_marginals (η hA hB : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hA0 : 0 ≤ hA) (hA1 : hA ≤ 1) (hB0 : 0 ≤ hB) (hB1 : hB ≤ 1) :
    0 ≤ η * hA ∧ η * hA ≤ η ∧
      (1 - η) / 2 ≤ (1 - η) * (1 / 2) + η * hB ∧
      (1 - η) * (1 / 2) + η * hB ≤ (1 + η) / 2 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Every Bernoulli pair in that rectangle has negative variance gap when `η < 1/3`. -/
theorem bernoulli_rectangle_negative (η a b : ℝ) (hη0 : 0 ≤ η) (hη : η < 1 / 3)
    (ha0 : 0 ≤ a) (ha : a ≤ η) (hb0 : (1 - η) / 2 ≤ b) (hb1 : b ≤ (1 + η) / 2) :
    a * (1 - a) - b * (1 - b) < 0 := by
  have hη2 : η < 1 / 2 := by linarith
  have haVar : a * (1 - a) ≤ η * (1 - η) := by
    have hdiff : η * (1 - η) - a * (1 - a) = (η - a) * (1 - η - a) := by ring
    have hrest : 0 ≤ 1 - η - a := by linarith
    have hgap : 0 ≤ η - a := by linarith
    nlinarith
  have hdist : |b - 1 / 2| ≤ η / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hbVar : (1 - η ^ 2) / 4 ≤ b * (1 - b) := by
    have hid : b * (1 - b) = 1 / 4 - (b - 1 / 2) ^ 2 := by ring
    have hsq : (b - 1 / 2) ^ 2 ≤ (η / 2) ^ 2 :=
      (sq_le_sq).2 (by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ η / 2)]
        exact hdist)
    have hpow : (η / 2) ^ 2 = η ^ 2 / 4 := by ring
    have hmin : 1 / 4 - η ^ 2 / 4 = (1 - η ^ 2) / 4 := by ring
    linarith
  have hscalar := two_point_contamination_gap η hη0 hη
  linarith

/-- Pushing a sample forward cannot increase the test distance. -/
theorem dTest_map_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (T : Ω → Ω') (hT : Measurable T) (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    dTest (P.map T) (Q.map T) ≤ dTest P Q := by
  refine csSup_le ?_ ?_
  · exact ⟨0, 0, measurable_const, fun _ => le_rfl, fun _ => zero_le_one,
      integrable_const 0, integrable_const 0, by simp⟩
  · intro t ht
    rcases ht with ⟨ψ, hmeas, h0, h1, hiP, hiQ, rfl⟩
    have hcomp : Measurable (ψ ∘ T) := hmeas.comp hT
    have hintP : Integrable (ψ ∘ T) P := by
      rw [← integrable_map_measure hiP.aestronglyMeasurable hT.aemeasurable]
      simpa [Function.comp] using hiP
    have hintQ : Integrable (ψ ∘ T) Q := by
      rw [← integrable_map_measure hiQ.aestronglyMeasurable hT.aemeasurable]
      simpa [Function.comp] using hiQ
    have hgap : ∫ y, ψ y ∂P.map T - ∫ y, ψ y ∂Q.map T =
        ∫ x, (ψ ∘ T) x ∂P - ∫ x, (ψ ∘ T) x ∂Q := by
      rw [integral_map hT.aemeasurable hmeas.aestronglyMeasurable,
        integral_map hT.aemeasurable hmeas.aestronglyMeasurable]
      rfl
    rw [hgap]
    exact test_gap_le_dTest P Q hcomp (fun x => h0 (T x)) (fun x => h1 (T x)) hintP hintQ

/-! ### Product Bernoulli integrals and the averaged product law -/

/-- A Bernoulli law on the two bits `false` and `true`. -/
noncomputable def bernoulliBit (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true

/-- Success probability of one bit: `1 - p` at `false` and `p` at `true`. -/
def bitProb (p : ℝ) : Bool → ℝ
  | false => 1 - p
  | true => p

lemma bitProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) : 0 ≤ bitProb p x := by
  cases x <;> simp [bitProb] <;> linarith

lemma bernoulliBit_isProbability {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBit p) := by
  refine isProbabilityMeasure_iff.mpr ?_
  simp only [bernoulliBit, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
  simp

lemma bernoulliBit_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) :
    bernoulliBit p {x} = ENNReal.ofReal (bitProb p x) := by
  cases x <;>
    simp [bernoulliBit, bitProb, add_apply, smul_apply, Measure.dirac_apply, smul_eq_mul,
      ENNReal.ofReal_zero]

/-- The integral of a two-bit function against one Bernoulli law. -/
lemma integral_bernoulliBit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂bernoulliBit p = (1 - p) * f false + p * f true := by
  have hfalse : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have htrue : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have hL : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    hfalse.smul_measure ENNReal.ofReal_ne_top
  have hR : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
    htrue.smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliBit, integral_add_measure hL hR, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

/-- A `[0,1]`-valued test on the four atoms, read as a function of two bits. -/
def bitTest (a00 a01 a10 a11 : ℝ) : Bool × Bool → ℝ
  | (false, false) => a00
  | (false, true) => a01
  | (true, false) => a10
  | (true, true) => a11

/-- The integral of a function of two independent Bernoulli bits is the four-cell sum. -/
theorem product_bernoulli_integral {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (φ : Bool × Bool → ℝ) :
    ∫ z, φ z ∂(bernoulliBit p).prod (bernoulliBit q) =
      φ (false, false) * ((1 - p) * (1 - q)) +
        φ (false, true) * ((1 - p) * q) +
        φ (true, false) * (p * (1 - q)) +
        φ (true, true) * (p * q) := by
  haveI : IsProbabilityMeasure (bernoulliBit p) := bernoulliBit_isProbability hp0 hp1
  haveI : IsProbabilityMeasure (bernoulliBit q) := bernoulliBit_isProbability hq0 hq1
  have hmeas : Measurable φ := Measurable.of_discrete
  let C : ℝ := |φ (false, false)| + |φ (false, true)| + |φ (true, false)| +
    |φ (true, true)| + 1
  have hC : ∀ z, ‖φ z‖ ≤ C := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;>
      simp only [Real.norm_eq_abs, C] <;>
      linarith [abs_nonneg (φ (false, false)), abs_nonneg (φ (false, true)),
        abs_nonneg (φ (true, false)), abs_nonneg (φ (true, true))]
  have hint : Integrable φ ((bernoulliBit p).prod (bernoulliBit q)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ hC)
  rw [integral_prod φ hint]
  have hinner (x : Bool) :
      ∫ y, φ (x, y) ∂bernoulliBit q = (1 - q) * φ (x, false) + q * φ (x, true) :=
    integral_bernoulliBit hq0 hq1 (fun y => φ (x, y))
  simp_rw [hinner]
  rw [integral_bernoulliBit hp0 hp1 (fun x => (1 - q) * φ (x, false) + q * φ (x, true))]
  ring

/-- The test distance between two product Bernoulli laws is the four-cell total variation. -/
theorem dTest_product_bernoulli {p q u v : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    dTest ((bernoulliBit p).prod (bernoulliBit q))
        ((bernoulliBit u).prod (bernoulliBit v)) =
      tvBernoulli p q u v := by
  haveI : IsProbabilityMeasure (bernoulliBit p) := bernoulliBit_isProbability hp0 hp1
  haveI : IsProbabilityMeasure (bernoulliBit q) := bernoulliBit_isProbability hq0 hq1
  haveI : IsProbabilityMeasure (bernoulliBit u) := bernoulliBit_isProbability hu0 hu1
  haveI : IsProbabilityMeasure (bernoulliBit v) := bernoulliBit_isProbability hv0 hv1
  let P := (bernoulliBit p).prod (bernoulliBit q)
  let Q := (bernoulliBit u).prod (bernoulliBit v)
  have hset : testGaps P Q = bernoulliTests p q u v := by
    ext t
    constructor
    · rintro ⟨φ, _, h0, h1, _, _, rfl⟩
      refine ⟨φ (false, false), φ (false, true), φ (true, false), φ (true, true),
        h0 _, h1 _, h0 _, h1 _, h0 _, h1 _, h0 _, h1 _, ?_⟩
      have hP := product_bernoulli_integral hp0 hp1 hq0 hq1 φ
      have hQ := product_bernoulli_integral hu0 hu1 hv0 hv1 φ
      simp only [testGap, P, Q] at hP hQ ⊢
      linarith
    · rintro ⟨a00, a01, a10, a11, h00, h00', h01, h01', h10, h10', h11, h11', rfl⟩
      let φ := bitTest a00 a01 a10 a11
      have h0 : ∀ z, 0 ≤ φ z := by
        rintro ⟨x, y⟩
        cases x <;> cases y
        · simpa [φ, bitTest] using h00
        · simpa [φ, bitTest] using h01
        · simpa [φ, bitTest] using h10
        · simpa [φ, bitTest] using h11
      have h1φ : ∀ z, φ z ≤ 1 := by
        rintro ⟨x, y⟩
        cases x <;> cases y
        · simpa [φ, bitTest] using h00'
        · simpa [φ, bitTest] using h01'
        · simpa [φ, bitTest] using h10'
        · simpa [φ, bitTest] using h11'
      have hint (R : Measure (Bool × Bool)) [IsProbabilityMeasure R] : Integrable φ R :=
        Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]
            exact h1φ z)
      refine ⟨φ, Measurable.of_discrete, h0, h1φ, hint P, hint Q, ?_⟩
      have hP := product_bernoulli_integral hp0 hp1 hq0 hq1 φ
      have hQ := product_bernoulli_integral hu0 hu1 hv0 hv1 φ
      simp only [φ, bitTest, testGap] at hP hQ ⊢
      linarith
  rw [dTest, hset]
  exact (tvBernoulli_isGreatest p q u v).csSup_eq

/-- The four-cell sum comparing `(ε, 1/2)` with `(0, 1/2)` is the test distance. -/
theorem two_point_hull_dTest {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    dTest ((bernoulliBit ε).prod (bernoulliBit (1 / 2)))
        ((bernoulliBit 0).prod (bernoulliBit (1 / 2))) = ε := by
  have hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have h00 : (0 : ℝ) ≤ 0 := le_rfl
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rw [dTest_product_bernoulli hε0 hε1 hhalf0 hhalf1 h00 h01 hhalf0 hhalf1]
  unfold tvBernoulli
  have hz1 : (1 - (0 : ℝ)) * (1 - 1 / 2) = 1 - 1 / 2 := by ring
  have hz2 : (1 - (0 : ℝ)) * (1 / 2) = 1 / 2 := by ring
  have hz3 : ε * (1 - 1 / 2) - (0 : ℝ) * (1 - 1 / 2) = ε * (1 - 1 / 2) := by ring
  have hz4 : ε * (1 / 2) - (0 : ℝ) * (1 / 2) = ε * (1 / 2) := by ring
  rw [hz1, hz2, hz3, hz4]
  have h1 : (1 - ε) * (1 - 1 / 2) - (1 - 1 / 2) = (1 - ε) / 2 - 1 / 2 := by ring
  have h2 : (1 - ε) * (1 / 2) - 1 / 2 = (1 - ε) / 2 - 1 / 2 := by ring
  have h3 : ε * (1 - 1 / 2) = ε / 2 := by ring
  have h4 : ε * (1 / 2) = ε / 2 := by ring
  rw [h1, h2, h3, h4]
  exact two_point_hull_distance ε hε0

/-- The average of the product laws `(ε, 0)` and `(ε, 1)` equals the product law `(ε, 1/2)`. -/
theorem two_point_midpoint_measure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ENNReal.ofReal (1 / 2) • (bernoulliBit ε).prod (bernoulliBit 0) +
        ENNReal.ofReal (1 / 2) • (bernoulliBit ε).prod (bernoulliBit 1) =
      (bernoulliBit ε).prod (bernoulliBit (1 / 2)) := by
  haveI : IsProbabilityMeasure (bernoulliBit ε) := bernoulliBit_isProbability hε0 hε1
  haveI : IsProbabilityMeasure (bernoulliBit (0 : ℝ)) :=
    bernoulliBit_isProbability (by norm_num) (by norm_num)
  haveI : IsProbabilityMeasure (bernoulliBit (1 : ℝ)) :=
    bernoulliBit_isProbability (by norm_num) (by norm_num)
  haveI : IsProbabilityMeasure (bernoulliBit ((1 : ℝ) / 2)) :=
    bernoulliBit_isProbability (by norm_num) (by norm_num)
  refine Measure.ext_of_singleton fun z => ?_
  rcases z with ⟨x, y⟩
  have hcell (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
      ((bernoulliBit a).prod (bernoulliBit b)) {(x, y)} =
        ENNReal.ofReal (bitProb a x * bitProb b y) := by
    haveI : IsProbabilityMeasure (bernoulliBit a) := bernoulliBit_isProbability ha0 ha1
    haveI : IsProbabilityMeasure (bernoulliBit b) := bernoulliBit_isProbability hb0 hb1
    rw [show ({(x, y)} : Set (Bool × Bool)) = {x} ×ˢ {y} by ext; simp,
      Measure.prod_prod, bernoulliBit_singleton ha0 ha1 x, bernoulliBit_singleton hb0 hb1 y,
      ENNReal.ofReal_mul (bitProb_nonneg ha0 ha1 x)]
  have hhalf0 : 0 ≤ (1 : ℝ) / 2 := by norm_num
  have hmass0 : 0 ≤ bitProb ε x * bitProb (0 : ℝ) y :=
    mul_nonneg (bitProb_nonneg hε0 hε1 x) (bitProb_nonneg (by norm_num) (by norm_num) y)
  have hmass1 : 0 ≤ bitProb ε x * bitProb (1 : ℝ) y :=
    mul_nonneg (bitProb_nonneg hε0 hε1 x) (bitProb_nonneg (by norm_num) (by norm_num) y)
  have hsum : (1 / 2) * (bitProb ε x * bitProb (0 : ℝ) y) +
      (1 / 2) * (bitProb ε x * bitProb (1 : ℝ) y) =
      bitProb ε x * bitProb ((1 : ℝ) / 2) y := by
    have hy : (1 / 2) * (bitProb (0 : ℝ) y + bitProb (1 : ℝ) y) = bitProb ((1 : ℝ) / 2) y := by
      cases y <;> simp [bitProb] <;> ring
    have hfac : (1 / 2) * (bitProb ε x * bitProb (0 : ℝ) y) +
        (1 / 2) * (bitProb ε x * bitProb (1 : ℝ) y) =
        bitProb ε x * ((1 / 2) * (bitProb (0 : ℝ) y + bitProb (1 : ℝ) y)) := by ring
    rw [hfac, hy]
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hcell ε 0 hε0 hε1 (by norm_num) (by norm_num),
    hcell ε 1 hε0 hε1 (by norm_num) (by norm_num),
    hcell ε (1 / 2) hε0 hε1 (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul hhalf0, ← ENNReal.ofReal_mul hhalf0, ← ENNReal.ofReal_add
      (mul_nonneg hhalf0 hmass0) (mul_nonneg hhalf0 hmass1), hsum]

end

/-! ### The n-fold threshold gap -/

noncomputable section

open ProbabilityTheory

/-- The hull distance `max(δ / 2, δ - 1 / 4)` between the single-observation classes. -/
def eta (δ : ℝ) : ℝ := max (δ / 2) (δ - 1 / 4)

theorem eta_le_three_quarters {δ : ℝ} (hδ : δ ≤ 1) : eta δ ≤ (3 : ℝ) / 4 := by
  unfold eta
  exact max_le (by linarith) (by linarith)

theorem eta_lt_one {δ : ℝ} (hδ : δ ≤ 1) : eta δ < 1 :=
  lt_of_le_of_lt (eta_le_three_quarters hδ) (by norm_num)

/-- The average of `n` copies of `X`. -/
def sampleAverage {Ω : Type*} {n : ℕ} (X : Ω → ℝ) (ω : Fin n → Ω) : ℝ :=
  (∑ i, X (ω i)) / (n : ℝ)

theorem unitInterval_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    variance X μ ≤ 1 / 4 := by
  have hnorm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1 := hbound.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hLp : MemLp X 2 μ :=
    MemLp.of_bound (p := 2) hX.aestronglyMeasurable 1 hnorm
  have hint : Integrable X μ :=
    (integrable_const (1 : ℝ)).mono' hX.aestronglyMeasurable
      (hnorm.mono fun ω h => by simpa using h)
  have hvar := variance_le_sub_mul_sub (a := (0 : ℝ)) (b := 1) hbound hX
  have hmean0 : 0 ≤ μ[X] := integral_nonneg_of_ae (hbound.mono fun ω h => h.1)
  have hmean1 : μ[X] ≤ 1 := by
    have hle : X ≤ᵐ[μ] fun _ => (1 : ℝ) := hbound.mono fun ω h => h.2
    have hint1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
    have := integral_mono_ae hint hint1 hle
    simpa [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ] using this
  have hquad : (1 - μ[X]) * μ[X] ≤ 1 / 4 := by
    nlinarith [sq_nonneg (μ[X] - 1 / 2)]
  linarith

theorem sampleAverage_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Ω → ℝ}
    (hX : Measurable X) : Measurable (sampleAverage (n := n) X) := by
  unfold sampleAverage
  refine Measurable.div_const ?_ (n : ℝ)
  refine Finset.measurable_sum _ fun i _ => hX.comp ?_
  exact measurable_pi_apply i

theorem sampleAverage_mem_Icc {Ω : Type*} {n : ℕ} (hn : 0 < n) {X : Ω → ℝ}
    (hbound : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ω : Fin n → Ω, sampleAverage (n := n) X ω ∈ Set.Icc (0 : ℝ) 1 := by
  intro ω
  unfold sampleAverage
  have hsum0 : 0 ≤ ∑ i : Fin n, X (ω i) :=
    Finset.sum_nonneg fun i _ => (hbound (ω i)).1
  have hsum1 : ∑ i : Fin n, X (ω i) ≤ (n : ℝ) := by
    have : ∑ i : Fin n, X (ω i) ≤ ∑ i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (hbound (ω i)).2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · exact div_nonneg hsum0 hn0.le
  · exact (div_le_one₀ hn0).mpr hsum1

theorem sampleAverage_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    ∫ ω, sampleAverage (n := n) X ω ∂Measure.pi (fun _ : Fin n => P) = ∫ x, X x ∂P := by
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => P) i) := inferInstance
  have hpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P)) := inferInstance
  have hint : Integrable X P := by
    have hnorm : ∀ᵐ ω ∂P, ‖X ω‖ ≤ 1 := hbound.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact (integrable_const (1 : ℝ)).mono' hX.aestronglyMeasurable
      (hnorm.mono fun ω h => by simpa using h)
  unfold sampleAverage
  have hcoord (i : Fin n) :
      ∫ ω : Fin n → Ω, X (ω i) ∂Measure.pi (fun _ : Fin n => P) = ∫ x, X x ∂P :=
    integral_comp_eval hX.aestronglyMeasurable
  have hsum : ∫ ω : Fin n → Ω, ∑ i, X (ω i) ∂Measure.pi (fun _ : Fin n => P) =
      ∑ i : Fin n, ∫ x, X x ∂P := by
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_comp_eval hint)]
    exact Finset.sum_congr rfl fun i _ => hcoord i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc ∫ ω, (∑ i, X (ω i)) / (n : ℝ) ∂Measure.pi (fun _ : Fin n => P)
      = (∫ ω, ∑ i, X (ω i) ∂Measure.pi (fun _ : Fin n => P)) / (n : ℝ) := by
        rw [integral_div]
    _ = ((n : ℝ) * ∫ x, X x ∂P) / (n : ℝ) := by
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∫ x, X x ∂P := by field_simp

theorem sampleAverage_variance_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hbound : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    variance (sampleAverage (n := n) X) (Measure.pi (fun _ : Fin n => P)) ≤
      1 / (4 * (n : ℝ)) := by
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => P) i) := inferInstance
  have hpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P)) := inferInstance
  have hvarX : variance X P ≤ 1 / 4 := unitInterval_variance_le hX hbound
  have hmem (i : Fin n) : MemLp X 2 ((fun _ : Fin n => P) i) := by
    have hnorm : ∀ᵐ ω ∂P, ‖X ω‖ ≤ 1 := hbound.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact MemLp.of_bound (p := 2) hX.aestronglyMeasurable 1 hnorm
  have hsum : variance (∑ i : Fin n, fun ω : Fin n → Ω => X (ω i))
      (Measure.pi (fun _ : Fin n => P)) = ∑ i : Fin n, variance X P := by
    simpa using variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ : Fin n => X) hmem
  have hcard : ∑ i : Fin n, variance X P = (n : ℝ) * variance X P := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hscale : variance (sampleAverage (n := n) X) (Measure.pi (fun _ : Fin n => P)) =
      (1 / (n : ℝ)) ^ 2 * variance (∑ i : Fin n, fun ω : Fin n → Ω => X (ω i))
        (Measure.pi (fun _ : Fin n => P)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hid : sampleAverage (n := n) X =
        fun ω => (1 / (n : ℝ)) * (∑ i : Fin n, X (ω i)) := by
      ext ω
      unfold sampleAverage
      field_simp
    rw [hid]
    simpa [div_eq_mul_inv] using
      variance_const_mul (1 / (n : ℝ))
        (∑ i : Fin n, fun ω : Fin n → Ω => X (ω i))
        (Measure.pi (fun _ : Fin n => P))
  have hle : (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * variance X P) ≤ 1 / (4 * (n : ℝ)) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hvar_nonneg : 0 ≤ variance X P := variance_nonneg _ _
    have : (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * variance X P) =
        variance X P / (n : ℝ) := by field_simp
    rw [this]
    have h4 : variance X P / (n : ℝ) ≤ (1 / 4) / (n : ℝ) := by
      exact div_le_div_of_nonneg_right hvarX hn0.le
    have hrewrite : (1 / 4) / (n : ℝ) = 1 / (4 * (n : ℝ)) := by field_simp
    linarith
  calc variance (sampleAverage (n := n) X) (Measure.pi (fun _ : Fin n => P))
      = (1 / (n : ℝ)) ^ 2 *
          variance (∑ i : Fin n, fun ω : Fin n → Ω => X (ω i))
            (Measure.pi (fun _ : Fin n => P)) := hscale
    _ = (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * variance X P) := by rw [hsum, hcard]
    _ ≤ 1 / (4 * (n : ℝ)) := hle

/-- Chebyshev's bound on one tail of the sample average, recorded as a real probability. -/
theorem sampleAverage_deviation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hbound : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    (Measure.pi (fun _ : Fin n => P)).real
        {ω | c ≤ |sampleAverage (n := n) X ω -
          ∫ η, sampleAverage (n := n) X η ∂Measure.pi (fun _ : Fin n => P)|} ≤
      (1 / (4 * (n : ℝ))) / c ^ 2 := by
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => P) i) := inferInstance
  have hpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P)) := inferInstance
  let μn := Measure.pi (fun _ : Fin n => P)
  let avg := sampleAverage (n := n) X
  have hbound_ae : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ hbound
  have hvar := sampleAverage_variance_le hX.aemeasurable hbound_ae hn
  have havg_bound : ∀ ω, avg ω ∈ Set.Icc (0 : ℝ) 1 := sampleAverage_mem_Icc hn hbound
  have hnorm : ∀ᵐ ω ∂μn, ‖avg ω‖ ≤ 1 := ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(havg_bound ω).1], by linarith [(havg_bound ω).2]⟩
  have hmeas : AEMeasurable avg μn := (sampleAverage_measurable hX).aemeasurable
  have hLp : MemLp avg 2 μn := MemLp.of_bound (p := 2) hmeas.aestronglyMeasurable 1 hnorm
  have hcheb := meas_ge_le_variance_div_sq hLp hc
  have hset : μn {ω | c ≤ |avg ω - μn[avg]|} ≠ ⊤ := measure_ne_top _ _
  have hreal : μn.real {ω | c ≤ |avg ω - μn[avg]|} ≤ variance avg μn / c ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_le_toReal hset ENNReal.ofReal_ne_top).mpr hcheb
      |>.trans_eq (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  have hdiv : variance avg μn / c ^ 2 ≤ (1 / (4 * (n : ℝ))) / c ^ 2 :=
    div_le_div_of_nonneg_right hvar (sq_nonneg _)
  exact le_trans hreal hdiv

theorem null_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hbound : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hmean : ∫ x, X x ∂P ≤ 1 / 2) :
    (Measure.pi (fun _ : Fin n => P)).real
        {ω | 1 / 2 + δ / 4 < sampleAverage (n := n) X ω} ≤ 4 / ((n : ℝ) * δ ^ 2) := by
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => P) i) := inferInstance
  have hpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P)) := inferInstance
  let μn := Measure.pi (fun _ : Fin n => P)
  let avg := sampleAverage (n := n) X
  have hmean_avg : μn[avg] = ∫ x, X x ∂P :=
    sampleAverage_mean hX.aemeasurable (ae_of_all _ hbound) hn
  have hc : (0 : ℝ) < δ / 4 := by linarith
  have hdev := sampleAverage_deviation_le (P := P) hX hbound hn hc
  have hsub : {ω | 1 / 2 + δ / 4 < avg ω} ⊆
      {ω | δ / 4 ≤ |avg ω - μn[avg]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hstrict : δ / 4 < avg ω - μn[avg] := by
      linarith [hmean, hω, hmean_avg]
    have hpos : 0 ≤ avg ω - μn[avg] := by linarith
    rw [abs_of_nonneg hpos]
    exact le_of_lt hstrict
  have hmono : μn.real {ω | 1 / 2 + δ / 4 < avg ω} ≤
      μn.real {ω | δ / 4 ≤ |avg ω - μn[avg]|} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hconst : (1 / (4 * (n : ℝ))) / (δ / 4) ^ 2 = 4 / ((n : ℝ) * δ ^ 2) := by
    field_simp
  have htail : μn.real {ω | 1 / 2 + δ / 4 < avg ω} ≤
      (1 / (4 * (n : ℝ))) / (δ / 4) ^ 2 := le_trans hmono hdev
  rwa [hconst] at htail

theorem margin_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hbound : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hmean : 1 / 2 + δ / 2 ≤ ∫ x, X x ∂P) :
    (Measure.pi (fun _ : Fin n => P)).real
        {ω | sampleAverage (n := n) X ω ≤ 1 / 2 + δ / 4} ≤ 4 / ((n : ℝ) * δ ^ 2) := by
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => P) i) := inferInstance
  have hpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P)) := inferInstance
  let μn := Measure.pi (fun _ : Fin n => P)
  let avg := sampleAverage (n := n) X
  have hmean_avg : μn[avg] = ∫ x, X x ∂P :=
    sampleAverage_mean hX.aemeasurable (ae_of_all _ hbound) hn
  have hc : (0 : ℝ) < δ / 4 := by linarith
  have hdev := sampleAverage_deviation_le (P := P) hX hbound hn hc
  have hsub : {ω | avg ω ≤ 1 / 2 + δ / 4} ⊆
      {ω | δ / 4 ≤ |avg ω - μn[avg]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hgap : δ / 4 ≤ μn[avg] - avg ω := by
      linarith [hmean, hω, hmean_avg]
    have hpos : 0 ≤ μn[avg] - avg ω := by linarith
    rw [abs_sub_comm, abs_of_nonneg hpos]
    exact hgap
  have hmono : μn.real {ω | avg ω ≤ 1 / 2 + δ / 4} ≤
      μn.real {ω | δ / 4 ≤ |avg ω - μn[avg]|} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hconst : (1 / (4 * (n : ℝ))) / (δ / 4) ^ 2 = 4 / ((n : ℝ) * δ ^ 2) := by
    field_simp
  have htail : μn.real {ω | avg ω ≤ 1 / 2 + δ / 4} ≤
      (1 / (4 * (n : ℝ))) / (δ / 4) ^ 2 := le_trans hmono hdev
  rwa [hconst] at htail

/-- The indicator that the sample average exceeds `1 / 2 + δ / 4` has expectation gap
at least `1 - 8 / (n δ ^ 2)` between a margin law and a null law. -/
theorem nfold_chebyshev_gap {Ω : Type*} [MeasurableSpace Ω]
    {Pnull Palt : Measure Ω} [IsProbabilityMeasure Pnull] [IsProbabilityMeasure Palt]
    {X : Ω → ℝ} (hX : Measurable X) (hbound : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hnull : ∫ x, X x ∂Pnull ≤ 1 / 2)
    (halt : 1 / 2 + δ / 2 ≤ ∫ x, X x ∂Palt) :
    (∫ ω, {η | 1 / 2 + δ / 4 < sampleAverage (n := n) X η}.indicator (fun _ => (1 : ℝ)) ω
        ∂Measure.pi (fun _ : Fin n => Palt)) -
      ∫ ω, {η | 1 / 2 + δ / 4 < sampleAverage (n := n) X η}.indicator (fun _ => (1 : ℝ)) ω
        ∂Measure.pi (fun _ : Fin n => Pnull) ≥
      1 - 8 / ((n : ℝ) * δ ^ 2) := by
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => Pnull) i) := inferInstance
  haveI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => Palt) i) := inferInstance
  let μnull := Measure.pi (fun _ : Fin n => Pnull)
  let μalt := Measure.pi (fun _ : Fin n => Palt)
  let tail : Set (Fin n → Ω) := {ω | 1 / 2 + δ / 4 < sampleAverage (n := n) X ω}
  have hmeas : MeasurableSet tail :=
    measurableSet_lt measurable_const (sampleAverage_measurable hX)
  have hnull_real := null_tail_le (P := Pnull) hX hbound hn hδ hnull
  have halt_miss := margin_tail_le (P := Palt) hX hbound hn hδ halt
  have huniv_null : μnull.real Set.univ = 1 := by
    simp [measureReal_def, measure_univ]
  have huniv_alt : μalt.real Set.univ = 1 := by
    simp [measureReal_def, measure_univ]
  have hcompl_alt : μalt.real tail + μalt.real tailᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hmeas, huniv_alt]
  have hmiss : μalt.real {ω | sampleAverage (n := n) X ω ≤ 1 / 2 + δ / 4} = μalt.real tailᶜ := by
    congr
    ext ω
    simp [tail]
  have halt_ge : 1 - 4 / ((n : ℝ) * δ ^ 2) ≤ μalt.real tail := by
    have : μalt.real tailᶜ ≤ 4 / ((n : ℝ) * δ ^ 2) := by
      rw [← hmiss]
      exact halt_miss
    linarith
  have hint_alt :
      ∫ ω, tail.indicator (fun _ => (1 : ℝ)) ω ∂μalt = μalt.real tail :=
    integral_indicator_one hmeas
  have hint_null :
      ∫ ω, tail.indicator (fun _ => (1 : ℝ)) ω ∂μnull = μnull.real tail :=
    integral_indicator_one hmeas
  have hnull_le : μnull.real tail ≤ 4 / ((n : ℝ) * δ ^ 2) := by
    simpa [μnull, tail] using hnull_real
  have hgoal :
      (∫ ω, {ω | 1 / 2 + δ / 4 < sampleAverage (n := n) X ω}.indicator (fun _ => (1 : ℝ)) ω ∂μalt) -
        ∫ ω, {ω | 1 / 2 + δ / 4 < sampleAverage (n := n) X ω}.indicator (fun _ => (1 : ℝ)) ω ∂μnull ≥
        1 - 8 / ((n : ℝ) * δ ^ 2) := by
    rw [hint_alt, hint_null]
    have hdiff : μalt.real tail - μnull.real tail ≥
        1 - 2 * (4 / ((n : ℝ) * δ ^ 2)) := by
      linarith [halt_ge, hnull_le]
    have htwice : 2 * (4 / ((n : ℝ) * δ ^ 2)) = 8 / ((n : ℝ) * δ ^ 2) := by
      field_simp
      norm_num
    linarith [hdiff, htwice]
  simpa [μalt, μnull] using hgoal

/-- `(J - I + 1) / 2` lies in `[0, 1]` when `I` and `J` do. -/
theorem foldStat_mem_Icc {Ω : Type*} {I J : Ω → ℝ}
    (hI : ∀ ω, I ω ∈ Set.Icc (0 : ℝ) 1) (hJ : ∀ ω, J ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ω, (J ω - I ω + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro ω
  refine ⟨?_, ?_⟩
  · have hJ0 := (hJ ω).1
    have hI1 := (hI ω).2
    linarith
  · have hJ1 := (hJ ω).2
    have hI0 := (hI ω).1
    linarith

theorem fold_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hbound : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1) : Integrable Z μ := by
  have hnorm : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1 := hbound.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact (integrable_const (1 : ℝ)).mono' hZ.aestronglyMeasurable
    (hnorm.mono fun ω h => by simpa using h)

theorem fold_mean_le_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I J : Ω → ℝ} (hI : Integrable I μ) (hJ : Integrable J μ)
    (hgap : ∫ ω, J ω ∂μ ≤ ∫ ω, I ω ∂μ) :
    ∫ ω, (J ω - I ω + 1) / 2 ∂μ ≤ 1 / 2 := by
  have hid := indicator_fold_expectation μ hI hJ
  linarith

theorem fold_mean_ge_margin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I J : Ω → ℝ} (hI : Integrable I μ) (hJ : Integrable J μ)
    {δ : ℝ} (hgap : δ ≤ (∫ ω, J ω ∂μ) - ∫ ω, I ω ∂μ) :
    1 / 2 + δ / 2 ≤ ∫ ω, (J ω - I ω + 1) / 2 ∂μ := by
  have hid := indicator_fold_expectation μ hI hJ
  linarith

/-- The folded endpoint statistic, averaged over `n` i.i.d. copies and thresholded,
separates the margin `q - p ≥ δ` from the null `q - p ≤ 0` by at least `1 - 8 / (n δ ^ 2)`. -/
theorem nfold_fold_gap {Ω : Type*} [MeasurableSpace Ω]
    {Pnull Palt : Measure Ω} [IsProbabilityMeasure Pnull] [IsProbabilityMeasure Palt]
    {I J : Ω → ℝ} (hIm : Measurable I) (hJm : Measurable J)
    (hI : ∀ ω, I ω ∈ Set.Icc (0 : ℝ) 1) (hJ : ∀ ω, J ω ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hnull : (∫ ω, J ω ∂Pnull) - ∫ ω, I ω ∂Pnull ≤ 0)
    (halt : δ ≤ (∫ ω, J ω ∂Palt) - ∫ ω, I ω ∂Palt) :
    (∫ ω, {η | 1 / 2 + δ / 4 < sampleAverage (n := n) (fun x => (J x - I x + 1) / 2) η}.indicator
          (fun _ => (1 : ℝ)) ω ∂Measure.pi (fun _ : Fin n => Palt)) -
      ∫ ω, {η | 1 / 2 + δ / 4 < sampleAverage (n := n) (fun x => (J x - I x + 1) / 2) η}.indicator
          (fun _ => (1 : ℝ)) ω ∂Measure.pi (fun _ : Fin n => Pnull) ≥
      1 - 8 / ((n : ℝ) * δ ^ 2) := by
  let X : Ω → ℝ := fun x => (J x - I x + 1) / 2
  have hX : Measurable X := ((hJm.sub hIm).add measurable_const).div_const 2
  have hbound : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1 := foldStat_mem_Icc hI hJ
  have hInull : Integrable I Pnull :=
    fold_integrable hIm.aemeasurable (ae_of_all _ hI)
  have hJnull : Integrable J Pnull :=
    fold_integrable hJm.aemeasurable (ae_of_all _ hJ)
  have hIalt : Integrable I Palt :=
    fold_integrable hIm.aemeasurable (ae_of_all _ hI)
  have hJalt : Integrable J Palt :=
    fold_integrable hJm.aemeasurable (ae_of_all _ hJ)
  have hnull_mean : ∫ x, X x ∂Pnull ≤ 1 / 2 :=
    fold_mean_le_half hInull hJnull (by linarith)
  have halt_mean : 1 / 2 + δ / 2 ≤ ∫ x, X x ∂Palt := fold_mean_ge_margin hIalt hJalt halt
  simpa [X] using nfold_chebyshev_gap hX hbound hn hδ hnull_mean halt_mean

theorem nfold_gap_exceeds_eta {δ n : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 0 < n)
    (h : 8 / (δ ^ 2 * (1 - eta δ)) < n) :
    eta δ < 1 - 8 / (n * δ ^ 2) := by
  have hη : eta δ < 1 := eta_lt_one hδ1
  have hden : 0 < δ ^ 2 * (1 - eta δ) := by
    have hδsq : 0 < δ ^ 2 := by positivity
    have hrest : 0 < 1 - eta δ := by linarith
    positivity
  have hnδ : 0 < n * δ ^ 2 := by
    have hδsq : 0 < δ ^ 2 := by positivity
    positivity
  have h8 : 8 < n * (δ ^ 2 * (1 - eta δ)) := (div_lt_iff₀ hden).mp h
  have hmul : n * (δ ^ 2 * (1 - eta δ)) = (1 - eta δ) * (n * δ ^ 2) := by ring
  have hstep : 8 / (n * δ ^ 2) < 1 - eta δ := by
    rw [div_lt_iff₀ hnδ]
    linarith
  linarith

theorem nfold_bound_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => 1 - 8 / ((n : ℝ) * δ ^ 2)) Filter.atTop (nhds 1) := by
  have hδsq : 0 < δ ^ 2 := by positivity
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * δ ^ 2) Filter.atTop Filter.atTop :=
    Tendsto.atTop_mul_const hδsq tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => 8 / ((n : ℝ) * δ ^ 2)) Filter.atTop (nhds 0) :=
    Tendsto.div_atTop tendsto_const_nhds hden
  simpa using tendsto_const_nhds.sub hdiv

/-- Any `[0, 1]`-valued integrable test has expectation gap at most `1`. -/
theorem bounded_integral_gap_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : Ω → ℝ} (hφ : Integrable φ μ) (hφν : Integrable φ ν)
    (_h0 : ∀ᵐ ω ∂μ, 0 ≤ φ ω) (h1 : ∀ᵐ ω ∂μ, φ ω ≤ 1)
    (h0ν : ∀ᵐ ω ∂ν, 0 ≤ φ ω) (h1ν : ∀ᵐ ω ∂ν, φ ω ≤ 1) :
    ∫ ω, φ ω ∂μ - ∫ ω, φ ω ∂ν ≤ 1 := by
  have hμ1 : ∫ ω, φ ω ∂μ ≤ 1 := by
    have hint1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
    have := integral_mono_ae hφ hint1 h1
    simpa [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ] using this
  have hν0 : 0 ≤ ∫ ω, φ ω ∂ν := integral_nonneg_of_ae h0ν
  have hν1 : ∫ ω, φ ω ∂ν ≤ 1 := by
    have hint1 : Integrable (fun _ : Ω => (1 : ℝ)) ν := integrable_const 1
    have := integral_mono_ae hφν hint1 h1ν
    simpa [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ] using this
  linarith

end

/-! ### The hull distance η(δ) -/

noncomputable section

/-- Masses of the four cells `(0,0)`, `(0,1)`, `(1,0)`, `(1,1)`. -/
abbrev CellMass := ℝ × ℝ × ℝ × ℝ

def cellMass (p q : ℝ) : CellMass :=
  ((1 - p) * (1 - q), (1 - p) * q, p * (1 - q), p * q)

def cellTV (μ ν : CellMass) : ℝ :=
  tvAtoms μ.1 μ.2.1 μ.2.2.1 μ.2.2.2 ν.1 ν.2.1 ν.2.2.1 ν.2.2.2

/-- Expectation of the folded statistic `(J - I + 1) / 2`. -/
def foldExpect (μ : CellMass) : ℝ :=
  μ.1 / 2 + μ.2.1 + μ.2.2.2 / 2

def cell01 (μ : CellMass) : ℝ := μ.2.1

def marginCells (δ : ℝ) : Set CellMass :=
  {μ | ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ p + δ ≤ q ∧ μ = cellMass p q}

def closedNullCells : Set CellMass :=
  {μ | ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ v ≤ u ∧ μ = cellMass u v}

lemma foldExpect_add (μ ν : CellMass) :
    foldExpect (μ + ν) = foldExpect μ + foldExpect ν := by
  rcases μ with ⟨a, b, c, d⟩
  rcases ν with ⟨a', b', c', d'⟩
  simp [foldExpect]
  ring

lemma foldExpect_smul (r : ℝ) (μ : CellMass) :
    foldExpect (r • μ) = r * foldExpect μ := by
  rcases μ with ⟨a, b, c, d⟩
  simp [foldExpect]
  ring

lemma foldExpect_sum {ι : Type*} (t : Finset ι) (z : ι → CellMass) :
    foldExpect (∑ i ∈ t, z i) = ∑ i ∈ t, foldExpect (z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [foldExpect]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, foldExpect_add, ih]

lemma cell01_add (μ ν : CellMass) : cell01 (μ + ν) = cell01 μ + cell01 ν := by
  rcases μ with ⟨a, b, c, d⟩
  rcases ν with ⟨a', b', c', d'⟩
  simp [cell01]

lemma cell01_smul (r : ℝ) (μ : CellMass) : cell01 (r • μ) = r * cell01 μ := by
  rcases μ with ⟨a, b, c, d⟩
  simp [cell01]

lemma cell01_sum {ι : Type*} (t : Finset ι) (z : ι → CellMass) :
    cell01 (∑ i ∈ t, z i) = ∑ i ∈ t, cell01 (z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [cell01]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cell01_add, ih]

lemma foldExpect_cellMass (p q : ℝ) :
    foldExpect (cellMass p q) = (1 + q - p) / 2 := by
  simp [foldExpect, cellMass]
  ring

lemma cell01_cellMass (p q : ℝ) : cell01 (cellMass p q) = (1 - p) * q := by
  simp [cell01, cellMass]

lemma fold_ge_of_mem_convexHull {s : Set CellMass} {c : ℝ}
    (hs : ∀ μ ∈ s, c ≤ foldExpect μ) {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ s) : c ≤ foldExpect μ := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hμ
  have hlin : foldExpect μ = ∑ i, w i * foldExpect (z i) := by
    rw [← hsum, foldExpect_sum]
    exact Finset.sum_congr rfl fun i _ => foldExpect_smul (w i) (z i)
  have hle : ∑ i, w i * c ≤ ∑ i, w i * foldExpect (z i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs (z i) (hz i)) (hw0 i)
  have hc : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

lemma fold_le_of_mem_convexHull {s : Set CellMass} {c : ℝ}
    (hs : ∀ μ ∈ s, foldExpect μ ≤ c) {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ s) : foldExpect μ ≤ c := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hμ
  have hlin : foldExpect μ = ∑ i, w i * foldExpect (z i) := by
    rw [← hsum, foldExpect_sum]
    exact Finset.sum_congr rfl fun i _ => foldExpect_smul (w i) (z i)
  have hle : ∑ i, w i * foldExpect (z i) ≤ ∑ i, w i * c :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs (z i) (hz i)) (hw0 i)
  have hc : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

lemma cell01_ge_of_mem_convexHull {s : Set CellMass} {c : ℝ}
    (hs : ∀ μ ∈ s, c ≤ cell01 μ) {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ s) : c ≤ cell01 μ := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hμ
  have hlin : cell01 μ = ∑ i, w i * cell01 (z i) := by
    rw [← hsum, cell01_sum]
    exact Finset.sum_congr rfl fun i _ => cell01_smul (w i) (z i)
  have hle : ∑ i, w i * c ≤ ∑ i, w i * cell01 (z i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs (z i) (hz i)) (hw0 i)
  have hc : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

lemma cell01_le_of_mem_convexHull {s : Set CellMass} {c : ℝ}
    (hs : ∀ μ ∈ s, cell01 μ ≤ c) {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ s) : cell01 μ ≤ c := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hμ
  have hlin : cell01 μ = ∑ i, w i * cell01 (z i) := by
    rw [← hsum, cell01_sum]
    exact Finset.sum_congr rfl fun i _ => cell01_smul (w i) (z i)
  have hle : ∑ i, w i * cell01 (z i) ≤ ∑ i, w i * c :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs (z i) (hz i)) (hw0 i)
  have hc : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

lemma continuous_foldExpect : Continuous foldExpect := by
  unfold foldExpect
  fun_prop

lemma continuous_cell01 : Continuous cell01 := by
  unfold cell01
  fun_prop

lemma continuous_cellTV_left (ν : CellMass) : Continuous fun μ => cellTV μ ν := by
  unfold cellTV tvAtoms
  fun_prop

lemma continuous_cellTV_right (μ : CellMass) : Continuous fun ν => cellTV μ ν := by
  unfold cellTV tvAtoms
  fun_prop

lemma fold_gap_le_cellTV (μ ν : CellMass) :
    foldExpect μ - foldExpect ν ≤ cellTV μ ν := by
  have hgap : atomGap (1 / 2) 1 0 (1 / 2)
      μ.1 μ.2.1 μ.2.2.1 μ.2.2.2 ν.1 ν.2.1 ν.2.2.1 ν.2.2.2 =
      foldExpect μ - foldExpect ν := by
    simp [atomGap, foldExpect]
    ring
  have hle := atomGap_le_tv (φ00 := (1 / 2 : ℝ)) (φ01 := 1) (φ10 := 0) (φ11 := (1 / 2 : ℝ))
    (a00 := μ.1) (a01 := μ.2.1) (a10 := μ.2.2.1) (a11 := μ.2.2.2)
    (b00 := ν.1) (b01 := ν.2.1) (b10 := ν.2.2.1) (b11 := ν.2.2.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hgap] at hle
  simpa [cellTV] using hle

lemma cell01_gap_le_cellTV (μ ν : CellMass) :
    cell01 μ - cell01 ν ≤ cellTV μ ν := by
  have hgap : atomGap 0 1 0 0
      μ.1 μ.2.1 μ.2.2.1 μ.2.2.2 ν.1 ν.2.1 ν.2.2.1 ν.2.2.2 =
      cell01 μ - cell01 ν := by
    simp [atomGap, cell01]
  have hle := atomGap_le_tv (φ00 := (0 : ℝ)) (φ01 := 1) (φ10 := 0) (φ11 := 0)
    (a00 := μ.1) (a01 := μ.2.1) (a10 := μ.2.2.1) (a11 := μ.2.2.2)
    (b00 := ν.1) (b01 := ν.2.1) (b10 := ν.2.2.1) (b11 := ν.2.2.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hgap] at hle
  simpa [cellTV] using hle

lemma margin_fold_ge {δ : ℝ} {μ : CellMass} (hμ : μ ∈ marginCells δ) :
    (1 + δ) / 2 ≤ foldExpect μ := by
  rcases hμ with ⟨p, q, _, _, _, _, hpq, rfl⟩
  rw [foldExpect_cellMass]
  linarith

lemma null_fold_le {μ : CellMass} (hμ : μ ∈ closedNullCells) :
    foldExpect μ ≤ 1 / 2 := by
  rcases hμ with ⟨u, v, _, _, _, _, hvu, rfl⟩
  rw [foldExpect_cellMass]
  linarith

lemma margin_cell01_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {μ : CellMass}
    (hμ : μ ∈ marginCells δ) : δ ≤ cell01 μ := by
  rcases hμ with ⟨p, q, hp0, _, _, hq1, hpq, rfl⟩
  rw [cell01_cellMass]
  have hp1 : p ≤ 1 - δ := by linarith
  have hquad : δ ≤ (1 - p) * (p + δ) := by
    have : (1 - p) * (p + δ) - δ = p * (1 - δ - p) := by ring
    have hpδ : 0 ≤ 1 - δ - p := by linarith
    nlinarith
  have hq : p + δ ≤ q := hpq
  have hmul : (1 - p) * (p + δ) ≤ (1 - p) * q :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  linarith

lemma null_cell01_le {μ : CellMass} (hμ : μ ∈ closedNullCells) :
    cell01 μ ≤ 1 / 4 := by
  rcases hμ with ⟨u, v, hu0, hu1, _, _, hvu, rfl⟩
  rw [cell01_cellMass]
  have hle : (1 - u) * v ≤ (1 - u) * u :=
    mul_le_mul_of_nonneg_left hvu (by linarith)
  have hbern : (1 - u) * u ≤ 1 / 4 := by
    nlinarith [sq_nonneg (u - 1 / 2)]
  linarith

lemma fold_ge_margin_hull {δ : ℝ} {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ (marginCells δ)) :
    (1 + δ) / 2 ≤ foldExpect μ :=
  fold_ge_of_mem_convexHull (fun _ h => margin_fold_ge h) hμ

lemma fold_le_null_hull {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ closedNullCells) :
    foldExpect μ ≤ 1 / 2 :=
  fold_le_of_mem_convexHull (fun _ h => null_fold_le h) hμ

lemma cell01_ge_margin_hull {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ (marginCells δ)) : δ ≤ cell01 μ :=
  cell01_ge_of_mem_convexHull (fun _ h => margin_cell01_ge hδ0 hδ1 h) hμ

lemma cell01_le_null_hull {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ closedNullCells) : cell01 μ ≤ 1 / 4 :=
  cell01_le_of_mem_convexHull (fun _ h => null_cell01_le h) hμ

lemma fold_ge_closed_margin {δ : ℝ} {μ : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ (marginCells δ))) :
    (1 + δ) / 2 ≤ foldExpect μ := by
  have hclosed : IsClosed {ν : CellMass | (1 + δ) / 2 ≤ foldExpect ν} :=
    isClosed_Ici.preimage continuous_foldExpect
  have hsub : convexHull ℝ (marginCells δ) ⊆ {ν | (1 + δ) / 2 ≤ foldExpect ν} :=
    fun _ h => fold_ge_margin_hull h
  exact (closure_minimal hsub hclosed) hμ

lemma fold_le_closed_null {μ : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ closedNullCells)) :
    foldExpect μ ≤ 1 / 2 := by
  have hclosed : IsClosed {ν : CellMass | foldExpect ν ≤ 1 / 2} :=
    isClosed_Iic.preimage continuous_foldExpect
  have hsub : convexHull ℝ closedNullCells ⊆ {ν | foldExpect ν ≤ 1 / 2} :=
    fun _ h => fold_le_null_hull h
  exact (closure_minimal hsub hclosed) hμ

lemma cell01_ge_closed_margin {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {μ : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ (marginCells δ))) : δ ≤ cell01 μ := by
  have hclosed : IsClosed {ν : CellMass | δ ≤ cell01 ν} :=
    isClosed_Ici.preimage continuous_cell01
  have hsub : convexHull ℝ (marginCells δ) ⊆ {ν | δ ≤ cell01 ν} :=
    fun _ h => cell01_ge_margin_hull hδ0 hδ1 h
  exact (closure_minimal hsub hclosed) hμ

lemma cell01_le_closed_null {μ : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ closedNullCells)) : cell01 μ ≤ 1 / 4 := by
  have hclosed : IsClosed {ν : CellMass | cell01 ν ≤ 1 / 4} :=
    isClosed_Iic.preimage continuous_cell01
  have hsub : convexHull ℝ closedNullCells ⊆ {ν | cell01 ν ≤ 1 / 4} :=
    fun _ h => cell01_le_null_hull h
  exact (closure_minimal hsub hclosed) hμ

/-- Every pair of laws in the two closed convex hulls is at least `δ / 2` apart. -/
theorem hull_tv_ge_half {δ : ℝ} {μ ν : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ (marginCells δ)))
    (hν : ν ∈ closure (convexHull ℝ closedNullCells)) :
    δ / 2 ≤ cellTV μ ν := by
  have hgap : δ / 2 ≤ foldExpect μ - foldExpect ν := by
    have := fold_ge_closed_margin hμ
    have := fold_le_closed_null hν
    linarith
  exact le_trans hgap (fold_gap_le_cellTV μ ν)

/-- When the margin is at least `1 / 4`, the cell `(0,1)` separates the hulls by `δ - 1 / 4`. -/
theorem hull_tv_ge_cell {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {μ ν : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ (marginCells δ)))
    (hν : ν ∈ closure (convexHull ℝ closedNullCells)) :
    δ - 1 / 4 ≤ cellTV μ ν := by
  have hgap : δ - 1 / 4 ≤ cell01 μ - cell01 ν := by
    have := cell01_ge_closed_margin hδ0 hδ1 hμ
    have := cell01_le_closed_null hν
    linarith
  exact le_trans hgap (cell01_gap_le_cellTV μ ν)

theorem hull_tv_ge_eta {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {μ ν : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ (marginCells δ)))
    (hν : ν ∈ closure (convexHull ℝ closedNullCells)) :
    eta δ ≤ cellTV μ ν := by
  unfold eta
  refine max_le (hull_tv_ge_half hμ hν) ?_
  by_cases hδ : (1 : ℝ) / 4 ≤ δ
  · exact hull_tv_ge_cell hδ0 hδ1 hμ hν
  · have : δ - 1 / 4 ≤ 0 := by linarith
    have htv : 0 ≤ cellTV μ ν := by
      unfold cellTV tvAtoms
      positivity
    linarith

def marginAverage (δ : ℝ) : CellMass :=
  (1 / 2 : ℝ) • cellMass 0 δ + (1 / 2 : ℝ) • cellMass (1 - δ) 1

lemma marginAverage_eq (δ : ℝ) :
    marginAverage δ = ((1 - δ) / 2, δ, 0, (1 - δ) / 2) := by
  ext <;> simp [marginAverage, cellMass] <;> ring

lemma marginAverage_mem_hull {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    marginAverage δ ∈ convexHull ℝ (marginCells δ) := by
  have h0 : cellMass 0 δ ∈ marginCells δ :=
    ⟨0, δ, le_rfl, by linarith, hδ0, hδ1, by linarith, rfl⟩
  have h1 : cellMass (1 - δ) 1 ∈ marginCells δ :=
    ⟨1 - δ, 1, by linarith, by linarith, by norm_num, le_rfl, by linarith, rfl⟩
  refine mem_convexHull_of_exists_fintype (ι := Fin 2)
    (fun i => if i = 0 then (1 / 2 : ℝ) else 1 / 2)
    (fun i => if i = 0 then cellMass 0 δ else cellMass (1 - δ) 1)
    ?_ ?_ ?_ ?_
  · intro i; split_ifs <;> norm_num
  · simp [Fin.sum_univ_two]
  · intro i; split_ifs <;> assumption
  · simp [marginAverage, Fin.sum_univ_two]

lemma fair_mem_null : cellMass (1 / 2) (1 / 2) ∈ closedNullCells :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, rfl⟩

theorem marginAverage_fair_tv {δ : ℝ} (hδ : (1 : ℝ) / 2 ≤ δ) (_hδ1 : δ ≤ 1) :
    cellTV (marginAverage δ) (cellMass (1 / 2) (1 / 2)) = δ - 1 / 4 := by
  have hfair : cellMass (1 / 2) (1 / 2) = ((1 : ℝ) / 4, 1 / 4, 1 / 4, 1 / 4) := by
    ext <;> simp [cellMass] <;> ring
  rw [marginAverage_eq, hfair]
  unfold cellTV tvAtoms
  have h00 : (1 - δ) / 2 - 4⁻¹ ≤ 0 := by norm_num; linarith
  have h01 : 0 ≤ δ - 4⁻¹ := by norm_num; linarith
  have h10 : (0 : ℝ) - 4⁻¹ ≤ 0 := by norm_num
  have h11 : (1 - δ) / 2 - 4⁻¹ ≤ 0 := by norm_num; linarith
  simp [max_eq_right h00, max_eq_left h01, max_eq_right h10, max_eq_right h11]

def hullRadius (δ : ℝ) : ℝ := Real.sqrt (1 - 2 * δ) / 2

def diagonalAverage (δ : ℝ) : CellMass :=
  (1 / 2 : ℝ) • cellMass (1 / 2 + hullRadius δ) (1 / 2 + hullRadius δ) +
    (1 / 2 : ℝ) • cellMass (1 / 2 - hullRadius δ) (1 / 2 - hullRadius δ)

lemma hullRadius_nonneg {δ : ℝ} : 0 ≤ hullRadius δ :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

lemma hullRadius_le_half {δ : ℝ} (hδ : δ ≤ 1 / 2) (hδ0 : 0 ≤ δ) :
    hullRadius δ ≤ 1 / 2 := by
  unfold hullRadius
  have hrad : 1 - 2 * δ ≤ 1 := by linarith
  have hsqrt : Real.sqrt (1 - 2 * δ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_one] at hsqrt
  linarith

lemma hullRadius_sq {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    hullRadius δ ^ 2 = (1 - 2 * δ) / 4 := by
  unfold hullRadius
  have hnonneg : 0 ≤ 1 - 2 * δ := by linarith
  field_simp
  rw [Real.sq_sqrt hnonneg]
  ring

lemma diagonal_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    0 ≤ 1 / 2 - hullRadius δ ∧ 1 / 2 + hullRadius δ ≤ 1 := by
  have hle := hullRadius_le_half hδ hδ0
  have h0 := hullRadius_nonneg (δ := δ)
  constructor <;> linarith

lemma diagonalAverage_mem_hull {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    diagonalAverage δ ∈ convexHull ℝ closedNullCells := by
  obtain ⟨hlo, hhi⟩ := diagonal_bounds hδ0 hδ
  have hplus : cellMass (1 / 2 + hullRadius δ) (1 / 2 + hullRadius δ) ∈ closedNullCells :=
    ⟨_, _, by linarith [hullRadius_nonneg (δ := δ)], hhi,
      by linarith [hullRadius_nonneg (δ := δ)], hhi, le_rfl, rfl⟩
  have hminus : cellMass (1 / 2 - hullRadius δ) (1 / 2 - hullRadius δ) ∈ closedNullCells :=
    ⟨_, _, hlo, by linarith [hullRadius_nonneg (δ := δ)],
      hlo, by linarith [hullRadius_nonneg (δ := δ)], le_rfl, rfl⟩
  refine mem_convexHull_of_exists_fintype (ι := Fin 2)
    (fun i => if i = 0 then (1 / 2 : ℝ) else 1 / 2)
    (fun i => if i = 0 then
      cellMass (1 / 2 + hullRadius δ) (1 / 2 + hullRadius δ)
      else cellMass (1 / 2 - hullRadius δ) (1 / 2 - hullRadius δ))
    ?_ ?_ ?_ ?_
  · intro i; split_ifs <;> norm_num
  · simp [Fin.sum_univ_two]
  · intro i; split_ifs <;> assumption
  · simp [diagonalAverage, Fin.sum_univ_two]

lemma diagonalAverage_eq {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    diagonalAverage δ = ((1 - δ) / 2, δ / 2, δ / 2, (1 - δ) / 2) := by
  set a := hullRadius δ
  have ha2 : a ^ 2 = (1 - 2 * δ) / 4 := hullRadius_sq hδ
  simp [diagonalAverage, cellMass, a]
  constructor
  · nlinarith [ha2]
  · constructor
    · nlinarith [ha2]
    · constructor
      · nlinarith [ha2]
      · nlinarith [ha2]

theorem marginAverage_diagonal_tv {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    cellTV (marginAverage δ) (diagonalAverage δ) = δ / 2 := by
  rw [marginAverage_eq, diagonalAverage_eq hδ]
  unfold cellTV tvAtoms
  have h00 : ((1 - δ) / 2 - (1 - δ) / 2 : ℝ) ≤ 0 := by linarith
  have h01 : 0 ≤ δ - δ / 2 := by linarith
  have h10 : -(δ / 2) ≤ 0 := by linarith
  have h11 : ((1 - δ) / 2 - (1 - δ) / 2 : ℝ) ≤ 0 := by linarith
  simp [max_eq_right h00, max_eq_left h01, max_eq_right h10, max_eq_right h11]
  ring

/-- The distance between the closed convex hulls equals `η(δ)`. -/
theorem eta_is_hull_distance {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sInf {t | ∃ μ ∈ closure (convexHull ℝ (marginCells δ)),
        ∃ ν ∈ closure (convexHull ℝ closedNullCells), t = cellTV μ ν} = eta δ := by
  let S := {t | ∃ μ ∈ closure (convexHull ℝ (marginCells δ)),
      ∃ ν ∈ closure (convexHull ℝ closedNullCells), t = cellTV μ ν}
  have hμ : marginAverage δ ∈ closure (convexHull ℝ (marginCells δ)) :=
    subset_closure (marginAverage_mem_hull (le_of_lt hδ0) hδ1)
  have hlower : ∀ t ∈ S, eta δ ≤ t := by
    intro t ht
    rcases ht with ⟨μ, hμ', ν, hν, rfl⟩
    exact hull_tv_ge_eta (le_of_lt hδ0) hδ1 hμ' hν
  have hbdd : BddBelow S := ⟨eta δ, hlower⟩
  have hne : S.Nonempty := by
    by_cases hhalf : δ ≤ 1 / 2
    · refine ⟨cellTV (marginAverage δ) (diagonalAverage δ), marginAverage δ, hμ,
        diagonalAverage δ, subset_closure (diagonalAverage_mem_hull (le_of_lt hδ0) hhalf), rfl⟩
    · push_neg at hhalf
      refine ⟨cellTV (marginAverage δ) (cellMass (1 / 2) (1 / 2)), marginAverage δ, hμ,
        cellMass (1 / 2) (1 / 2), subset_closure (subset_convexHull ℝ _ fair_mem_null), rfl⟩
  refine le_antisymm ?_ (le_csInf hne hlower)
  by_cases hhalf : δ ≤ 1 / 2
  · have hmem : δ / 2 ∈ S :=
      ⟨marginAverage δ, hμ, diagonalAverage δ,
        subset_closure (diagonalAverage_mem_hull (le_of_lt hδ0) hhalf),
        (marginAverage_diagonal_tv (le_of_lt hδ0) hhalf).symm⟩
    have heta : eta δ = δ / 2 := by
      unfold eta
      exact max_eq_left (by linarith)
    rw [heta]
    exact csInf_le hbdd hmem
  · push_neg at hhalf
    have hmem : δ - 1 / 4 ∈ S :=
      ⟨marginAverage δ, hμ, cellMass (1 / 2) (1 / 2),
        subset_closure (subset_convexHull ℝ _ fair_mem_null),
        (marginAverage_fair_tv (le_of_lt hhalf) hδ1).symm⟩
    have heta : eta δ = δ - 1 / 4 := by
      unfold eta
      exact max_eq_right (by linarith)
    rw [heta]
    exact csInf_le hbdd hmem

theorem eta_eq_half {δ : ℝ} (hδ : δ ≤ 1 / 2) : eta δ = δ / 2 := by
  unfold eta
  exact max_eq_left (by linarith)

theorem eta_eq_cell {δ : ℝ} (hδ : (1 : ℝ) / 2 ≤ δ) : eta δ = δ - 1 / 4 := by
  unfold eta
  exact max_eq_right (by linarith)

/-- For `δ ≥ 3/4` the hull distance equals the pairwise constant. -/
theorem eta_eq_kappa {δ : ℝ} (hδ : (3 : ℝ) / 4 ≤ δ) : eta δ = kappa δ := by
  have hhalf : (1 : ℝ) / 2 ≤ δ := by linarith
  rw [eta_eq_cell hhalf]
  unfold kappa
  split_ifs with hle
  · have : δ = (3 : ℝ) / 4 := le_antisymm hle hδ
    subst this
    have hsqrt : Real.sqrt (1 - (3 : ℝ) / 4) = 1 / 2 := by
      rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  · rfl

lemma cellTV_cellMass (p q u v : ℝ) :
    cellTV (cellMass p q) (cellMass u v) = tvBernoulli p q u v := by
  simp [cellTV, cellMass, tvAtoms, tvBernoulli]

def testExpect (φ00 φ01 φ10 φ11 : ℝ) (μ : CellMass) : ℝ :=
  φ00 * μ.1 + φ01 * μ.2.1 + φ10 * μ.2.2.1 + φ11 * μ.2.2.2

lemma testExpect_add (φ00 φ01 φ10 φ11 : ℝ) (μ ν : CellMass) :
    testExpect φ00 φ01 φ10 φ11 (μ + ν) =
      testExpect φ00 φ01 φ10 φ11 μ + testExpect φ00 φ01 φ10 φ11 ν := by
  rcases μ with ⟨a, b, c, d⟩
  rcases ν with ⟨a', b', c', d'⟩
  simp [testExpect]
  ring

lemma testExpect_smul (φ00 φ01 φ10 φ11 r : ℝ) (μ : CellMass) :
    testExpect φ00 φ01 φ10 φ11 (r • μ) = r * testExpect φ00 φ01 φ10 φ11 μ := by
  rcases μ with ⟨a, b, c, d⟩
  simp [testExpect]
  ring

lemma testExpect_sum {ι : Type*} (φ00 φ01 φ10 φ11 : ℝ) (t : Finset ι) (z : ι → CellMass) :
    testExpect φ00 φ01 φ10 φ11 (∑ i ∈ t, z i) =
      ∑ i ∈ t, testExpect φ00 φ01 φ10 φ11 (z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [testExpect]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, testExpect_add, ih]

lemma testExpect_le_of_mem_convexHull {s : Set CellMass} {c φ00 φ01 φ10 φ11 : ℝ}
    (hs : ∀ μ ∈ s, testExpect φ00 φ01 φ10 φ11 μ ≤ c) {μ : CellMass}
    (hμ : μ ∈ convexHull ℝ s) : testExpect φ00 φ01 φ10 φ11 μ ≤ c := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hμ
  have hlin : testExpect φ00 φ01 φ10 φ11 μ =
      ∑ i, w i * testExpect φ00 φ01 φ10 φ11 (z i) := by
    rw [← hsum, testExpect_sum]
    exact Finset.sum_congr rfl fun i _ => testExpect_smul φ00 φ01 φ10 φ11 (w i) (z i)
  have hle : ∑ i, w i * testExpect φ00 φ01 φ10 φ11 (z i) ≤ ∑ i, w i * c :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hs (z i) (hz i)) (hw0 i)
  have hc : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

lemma continuous_testExpect (φ00 φ01 φ10 φ11 : ℝ) :
    Continuous (testExpect φ00 φ01 φ10 φ11) := by
  unfold testExpect
  fun_prop

lemma testExpect_le_closed {s : Set CellMass} {c φ00 φ01 φ10 φ11 : ℝ}
    (hs : ∀ μ ∈ s, testExpect φ00 φ01 φ10 φ11 μ ≤ c) {μ : CellMass}
    (hμ : μ ∈ closure (convexHull ℝ s)) :
    testExpect φ00 φ01 φ10 φ11 μ ≤ c := by
  have hclosed : IsClosed {ν : CellMass | testExpect φ00 φ01 φ10 φ11 ν ≤ c} :=
    isClosed_Iic.preimage (continuous_testExpect φ00 φ01 φ10 φ11)
  have hsub : convexHull ℝ s ⊆ {ν | testExpect φ00 φ01 φ10 φ11 ν ≤ c} :=
    fun _ h => testExpect_le_of_mem_convexHull hs h
  exact (closure_minimal hsub hclosed) hμ

lemma test_gap_le_cellTV {φ00 φ01 φ10 φ11 : ℝ}
    (h00 : 0 ≤ φ00) (h00' : φ00 ≤ 1) (h01 : 0 ≤ φ01) (h01' : φ01 ≤ 1)
    (h10 : 0 ≤ φ10) (h10' : φ10 ≤ 1) (h11 : 0 ≤ φ11) (h11' : φ11 ≤ 1)
    (μ ν : CellMass) :
    testExpect φ00 φ01 φ10 φ11 μ - testExpect φ00 φ01 φ10 φ11 ν ≤ cellTV μ ν := by
  have hgap : atomGap φ00 φ01 φ10 φ11
      μ.1 μ.2.1 μ.2.2.1 μ.2.2.2 ν.1 ν.2.1 ν.2.2.1 ν.2.2.2 =
      testExpect φ00 φ01 φ10 φ11 μ - testExpect φ00 φ01 φ10 φ11 ν := by
    simp [atomGap, testExpect]
    ring
  have hle := atomGap_le_tv h00 h00' h01 h01' h10 h10' h11 h11'
    (a00 := μ.1) (a01 := μ.2.1) (a10 := μ.2.2.1) (a11 := μ.2.2.2)
    (b00 := ν.1) (b01 := ν.2.1) (b10 := ν.2.2.1) (b11 := ν.2.2.2)
  rw [hgap] at hle
  simpa [cellTV] using hle

lemma agreeing_null_expect_le {p q u v : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (huv : v ≤ u)
    (hagree : 1 / 4 ≤ (1 - p) * (1 - q)) :
    testExpect (1 - 1 / (2 * Real.sqrt ((1 - p) * (1 - q)))) 1 0 0 (cellMass u v) ≤
      Real.sqrt ((1 - p) * (1 - q)) / 2 := by
  let s := Real.sqrt ((1 - p) * (1 - q))
  let c := 1 - 1 / (2 * s)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs12 : 1 / 2 ≤ s := by
    have : (1 / 2) ^ 2 ≤ (1 - p) * (1 - q) := by nlinarith
    exact sqrt_ge_of_sq hs0 (by norm_num) (by
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ (1 - p) * (1 - q))]
      nlinarith)
  have hEQ : (1 - u) * (c + (1 - c) * v) ≤ s / 2 := by
    have hc1 : c ≤ 1 := by
      have : 0 ≤ 1 / (2 * s) := by
        have : 0 < s := by linarith
        positivity
      linarith
    have hcmp : c + (1 - c) * v ≤ c + (1 - c) * u := by nlinarith [huv, hc1]
    have hmul : (1 - u) * (c + (1 - c) * v) ≤ (1 - u) * (c + (1 - c) * u) :=
      mul_le_mul_of_nonneg_left hcmp (by linarith)
    have hid : (1 - u) * (c + (1 - c) * u) = (1 - u) - (1 - c) * (1 - u) ^ 2 := by ring
    have hb : 1 - c = 1 / (2 * s) := by simp [c]
    have hspos : 0 < s := by linarith
    have hmax : (1 - u) - (1 / (2 * s)) * (1 - u) ^ 2 ≤ s / 2 := by
      have : s / 2 - ((1 - u) - (1 / (2 * s)) * (1 - u) ^ 2) =
          (1 / (2 * s)) * ((1 - u) - s) ^ 2 := by
        field_simp
        ring
      nlinarith [sq_nonneg ((1 - u) - s)]
    have hquad : (1 - u) - (1 - c) * (1 - u) ^ 2 ≤ s / 2 := by
      simpa [hb] using hmax
    linarith
  have hform : testExpect c 1 0 0 (cellMass u v) = (1 - u) * (c + (1 - c) * v) := by
    simp [testExpect, cellMass]
    ring
  linarith

lemma agreeing_alt_expect {p q : ℝ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hagree : 1 / 4 ≤ (1 - p) * (1 - q)) :
    testExpect (1 - 1 / (2 * Real.sqrt ((1 - p) * (1 - q)))) 1 0 0 (cellMass p q) =
      (1 - p) - Real.sqrt ((1 - p) * (1 - q)) / 2 := by
  let s := Real.sqrt ((1 - p) * (1 - q))
  let c := 1 - 1 / (2 * s)
  have hs2 : s ^ 2 = (1 - p) * (1 - q) := Real.sq_sqrt (by nlinarith)
  have hs12 : 1 / 2 ≤ s := by
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have : (1 / 2) ^ 2 ≤ (1 - p) * (1 - q) := by nlinarith
    exact sqrt_ge_of_sq hs0 (by norm_num) (by
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ (1 - p) * (1 - q))]
      nlinarith)
  have hspos : s ≠ 0 := by linarith
  have hcancel : s ^ 2 * (1 / (2 * s)) = s / 2 := by field_simp [hspos]
  have hsdef : Real.sqrt ((1 - p) * (1 - q)) = s := rfl
  simp [testExpect, cellMass, hsdef]
  rw [← hs2]
  have hmul : (1 - 1 / (2 * s)) * s ^ 2 = s ^ 2 - s / 2 := by
    rw [sub_mul, one_mul, mul_comm (1 / (2 * s)), hcancel]
  have hsum : s ^ 2 + (1 - p) * q = 1 - p := by
    rw [hs2]
    ring
  have hgoal : (1 - 1 / (2 * s)) * s ^ 2 + (1 - p) * q = 1 - p - s / 2 := by
    rw [hmul]
    linarith [hsum]
  convert hgoal
  field_simp [hspos]

lemma agreeing_c_bounds {p q : ℝ} (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hagree : 1 / 4 ≤ (1 - p) * (1 - q)) :
    0 ≤ 1 - 1 / (2 * Real.sqrt ((1 - p) * (1 - q))) ∧
      1 - 1 / (2 * Real.sqrt ((1 - p) * (1 - q))) ≤ 1 := by
  let s := Real.sqrt ((1 - p) * (1 - q))
  let c := 1 - 1 / (2 * s)
  have hs12 : 1 / 2 ≤ s := by
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have : (1 / 2) ^ 2 ≤ (1 - p) * (1 - q) := by nlinarith
    exact sqrt_ge_of_sq hs0 (by norm_num) (by
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ (1 - p) * (1 - q))]
      nlinarith)
  have hspos : 0 < s := by linarith
  constructor
  · have : 1 / (2 * s) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * s)]
      linarith
    linarith
  · have : 0 ≤ 1 / (2 * s) := by positivity
    linarith

/-- For one product alternative with `q ≥ p`, the distance to the closed convex hull
of the closed null half-plane equals the distance to that half-plane. -/
theorem rho_is_hull_distance {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q) :
    sInf {t | ∃ ν ∈ closure (convexHull ℝ closedNullCells),
        t = cellTV (cellMass p q) ν} = rho p q := by
  let S := {t | ∃ ν ∈ closure (convexHull ℝ closedNullCells),
      t = cellTV (cellMass p q) ν}
  have hnull_mem {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
      (huv : v ≤ u) :
      cellMass u v ∈ closure (convexHull ℝ closedNullCells) :=
    subset_closure (subset_convexHull ℝ _ ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩)
  have hlower : ∀ t ∈ S, rho p q ≤ t := by
    intro t ht
    rcases ht with ⟨ν, hν, rfl⟩
    by_cases h1 : 1 / 4 ≤ (1 - p) * (1 - q)
    · let s := Real.sqrt ((1 - p) * (1 - q))
      let c := 1 - 1 / (2 * s)
      have hrho : rho p q = (1 - p) - s := by
        unfold rho
        rw [if_pos h1]
      have hc := agreeing_c_bounds hp0 hq1 h1
      have hnull : ∀ μ ∈ closedNullCells, testExpect c 1 0 0 μ ≤ s / 2 := by
        intro μ hμ
        rcases hμ with ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
        exact agreeing_null_expect_le hp0 hp1 hq0 hq1 hu0 hu1 hv0 hv1 huv h1
      have hνle := testExpect_le_closed hnull hν
      have hP : testExpect c 1 0 0 (cellMass p q) = (1 - p) - s / 2 := by
        simpa [c, s] using agreeing_alt_expect hp0 hq1 h1
      have hgap : (1 - p) - s ≤
          testExpect c 1 0 0 (cellMass p q) - testExpect c 1 0 0 ν := by
        linarith
      have hc0 : 0 ≤ c := by
        change 0 ≤ 1 - 1 / (2 * Real.sqrt ((1 - p) * (1 - q)))
        exact hc.1
      have hc1 : c ≤ 1 := by
        change 1 - 1 / (2 * Real.sqrt ((1 - p) * (1 - q))) ≤ 1
        exact hc.2
      have htv := test_gap_le_cellTV (φ00 := c) (φ01 := 1) (φ10 := 0) (φ11 := 0)
        hc0 hc1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (cellMass p q) ν
      rw [hrho]
      linarith
    · by_cases h2 : 1 / 4 ≤ p * q
      · -- Reflection `(I,J) ↦ (1-J, 1-I)` sends the first-case test to `(0,1,0,c)`.
        let s := Real.sqrt (p * q)
        let c := 1 - 1 / (2 * s)
        have hrev : 1 / 4 ≤ (1 - (1 - q)) * (1 - (1 - p)) := by
          have : (1 - (1 - q)) * (1 - (1 - p)) = p * q := by ring
          linarith
        have hrho : rho p q = q - s := by
          unfold rho
          rw [if_neg h1, if_pos h2]
        have hc := agreeing_c_bounds (p := 1 - q) (q := 1 - p) (by linarith) (by linarith) hrev
        have hsqrt : Real.sqrt ((1 - (1 - q)) * (1 - (1 - p))) = s := by
          calc
            Real.sqrt ((1 - (1 - q)) * (1 - (1 - p)))
                = Real.sqrt (p * q) := congrArg Real.sqrt (by ring)
            _ = s := rfl
        have hcdef : (1 - 1 / (2 * Real.sqrt ((1 - (1 - q)) * (1 - (1 - p))))) = c :=
          congrArg (fun t : ℝ => 1 - 1 / (2 * t)) hsqrt
        have hc0 : 0 ≤ c := by
          rw [← hcdef]
          exact hc.1
        have hc1 : c ≤ 1 := by
          rw [← hcdef]
          exact hc.2
        have hnull : ∀ μ ∈ closedNullCells, testExpect 0 1 0 c μ ≤ s / 2 := by
          intro μ hμ
          rcases hμ with ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
          have href := agreeing_null_expect_le (p := 1 - q) (q := 1 - p)
            (u := 1 - v) (v := 1 - u)
            (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hrev
          have hswap : testExpect c 1 0 0 (cellMass (1 - v) (1 - u)) =
              testExpect 0 1 0 c (cellMass u v) := by
            simp [testExpect, cellMass]
            ring
          rw [hcdef, hsqrt] at href
          rwa [hswap] at href
        have hνle := testExpect_le_closed hnull hν
        have hP0 := agreeing_alt_expect (p := 1 - q) (q := 1 - p) (by linarith) (by linarith) hrev
        have hswapP : testExpect c 1 0 0 (cellMass (1 - q) (1 - p)) =
            testExpect 0 1 0 c (cellMass p q) := by
          simp [testExpect, cellMass]
          ring
        have hP : testExpect 0 1 0 c (cellMass p q) = q - s / 2 := by
          rw [hcdef, hsqrt] at hP0
          have hq : (1 : ℝ) - (1 - q) = q := by ring
          rw [hq] at hP0
          rwa [← hswapP]
        have hgap : q - s ≤
            testExpect 0 1 0 c (cellMass p q) - testExpect 0 1 0 c ν := by
          linarith
        have htv := test_gap_le_cellTV (φ00 := 0) (φ01 := 1) (φ10 := 0) (φ11 := c)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hc0 hc1 (cellMass p q) ν
        rw [hrho]
        linarith
      · have hrho : rho p q = (1 - p) * q - 1 / 4 := by
          unfold rho
          rw [if_neg h1, if_neg h2]
        have hnull : ∀ μ ∈ closedNullCells, testExpect 0 1 0 0 μ ≤ 1 / 4 := by
          intro μ hμ
          rcases hμ with ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
          have := null_cell01_le (μ := cellMass u v) ⟨u, v, hu0, hu1, hv0, hv1, huv, rfl⟩
          simpa [testExpect, cell01, cellMass] using this
        have hνle := testExpect_le_closed hnull hν
        have hP : testExpect 0 1 0 0 (cellMass p q) = (1 - p) * q := by
          simp [testExpect, cellMass]
        have hgap : (1 - p) * q - 1 / 4 ≤
            testExpect 0 1 0 0 (cellMass p q) - testExpect 0 1 0 0 ν := by
          linarith
        have htv := test_gap_le_cellTV (φ00 := 0) (φ01 := 1) (φ10 := 0) (φ11 := 0)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (cellMass p q) ν
        rw [hrho]
        linarith
  have hbdd : BddBelow S := ⟨rho p q, hlower⟩
  have hatt := rho_isLeast hp0 hp1 hq0 hq1 hpq
  obtain ⟨u, v, hu0, hu1, hv0, hv1, huv, htv⟩ := hatt.1
  have hmem : rho p q ∈ S :=
    ⟨cellMass u v, hnull_mem hu0 hu1 hv0 hv1 huv, by
      rw [cellTV_cellMass, htv]⟩
  have hne : S.Nonempty := ⟨rho p q, hmem⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf hne hlower)

/-- A measurable selection cannot increase the test distance, so neither can a
supremum or an infimum over a family of selections. -/
theorem dTest_selection_bounds {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Ts : Set (Ω → Ω')) (hT : ∀ T ∈ Ts, Measurable T) (hne : Ts.Nonempty) :
    sSup {d | ∃ T ∈ Ts, d = dTest (P.map T) (Q.map T)} ≤ dTest P Q ∧
      sInf {d | ∃ T ∈ Ts, d = dTest (P.map T) (Q.map T)} ≤ dTest P Q := by
  let S := {d | ∃ T ∈ Ts, d = dTest (P.map T) (Q.map T)}
  have hle : ∀ d ∈ S, d ≤ dTest P Q := by
    intro d hd
    rcases hd with ⟨T, hmem, rfl⟩
    haveI : IsProbabilityMeasure (P.map T) := inferInstance
    haveI : IsProbabilityMeasure (Q.map T) := inferInstance
    exact dTest_map_le T (hT T hmem) P Q
  have hneS : S.Nonempty := by
    obtain ⟨T, hmem⟩ := hne
    exact ⟨dTest (P.map T) (Q.map T), T, hmem, rfl⟩
  have hbdd : BddAbove S := ⟨dTest P Q, hle⟩
  have hbddBelow : BddBelow S := by
    refine ⟨-1, ?_⟩
    intro d hd
    rcases hd with ⟨T, hmem, rfl⟩
    haveI : IsProbabilityMeasure (P.map T) := inferInstance
    haveI : IsProbabilityMeasure (Q.map T) := inferInstance
    have hzero : (0 : ℝ) ∈ testGaps (P.map T) (Q.map T) :=
      ⟨0, measurable_const, fun _ => le_rfl, fun _ => zero_le_one,
        integrable_const 0, integrable_const 0, by simp⟩
    have hbddT : BddAbove (testGaps (P.map T) (Q.map T)) := by
      refine ⟨1, ?_⟩
      intro t ht
      rcases ht with ⟨ψ, _, hψ0, hψ1, hiψP, hiψQ, rfl⟩
      have hP := integral_test_le_one (P.map T) hψ1 hiψP
      have hQ : 0 ≤ ∫ x, ψ x ∂Q.map T := integral_nonneg hψ0
      linarith
    have : (0 : ℝ) ≤ dTest (P.map T) (Q.map T) := le_csSup hbddT hzero
    linarith
  constructor
  · exact csSup_le hneS hle
  · obtain ⟨d, hd⟩ := hneS
    exact (csInf_le hbddBelow hd).trans (hle d hd)

theorem eta_lt_kappa {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < (3 : ℝ) / 4) :
    eta δ < kappa δ := by
  have hkappa : kappa δ = 1 - Real.sqrt (1 - δ) := by
    unfold kappa
    rw [if_pos (le_of_lt hδ)]
  rw [hkappa]
  set s := Real.sqrt (1 - δ)
  have hs : s ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  by_cases hhalf : δ ≤ 1 / 2
  · rw [eta_eq_half hhalf]
    have hpos : 0 < 1 - s := by linarith
    have hdiff : 1 - s - (1 - s ^ 2) / 2 = (1 - s) * (1 - s) / 2 := by ring
    have hδs : δ / 2 = (1 - s ^ 2) / 2 := by linarith
    have : 0 < 1 - s - δ / 2 := by
      rw [hδs, ← sub_pos]
      nlinarith
    linarith
  · push_neg at hhalf
    rw [eta_eq_cell (le_of_lt hhalf)]
    have hs_half : (1 : ℝ) / 2 < s := by
      have : (1 : ℝ) / 2 = Real.sqrt (1 / 4) := by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hdiff : 1 - s - (1 - s ^ 2 - 1 / 4) = (s - 1 / 2) ^ 2 := by ring
    have hpos : 0 < (s - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hδs : δ - 1 / 4 = 1 - s ^ 2 - 1 / 4 := by linarith
    linarith

end

/-! ### Proposition 15: a far atom reverses every robust variance comparison -/

noncomputable section

open ProbabilityTheory

/-- An interval observation, recorded by its two endpoints. -/
abbrev IntervalObs := ℝ × ℝ

/-- The law is supported on pairs with lower endpoint at most the upper endpoint. -/
def intervalLaw (P : Measure IntervalObs) : Prop := ∀ᵐ I ∂P, I.1 ≤ I.2

/-- Variances of measurable selections with finite second moment. -/
def selectionVariances (P : Measure IntervalObs) : Set ℝ :=
  {v | ∃ Z : IntervalObs → ℝ, Measurable Z ∧
      (∀ᵐ I ∂P, I.1 ≤ Z I ∧ Z I ≤ I.2) ∧
      Integrable (fun I => Z I ^ 2) P ∧
      v = variance Z P}

/-- Sharp upper variance: the supremum over selections. -/
noncomputable def upperVariance (P : Measure IntervalObs) : ℝ := sSup (selectionVariances P)

/-- Sharp lower variance: the infimum over selections. -/
noncomputable def lowerVariance (P : Measure IntervalObs) : ℝ := sInf (selectionVariances P)

lemma sq_le_endpoint_sq {l u z : ℝ} (hlz : l ≤ z) (hzu : z ≤ u) (_hlu : l ≤ u) :
    z ^ 2 ≤ l ^ 2 + u ^ 2 := by
  by_cases hz : 0 ≤ z
  · have : z ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hz, abs_of_nonneg (le_trans hz hzu)])
    linarith [sq_nonneg l]
  · have hz' : z < 0 := lt_of_not_ge hz
    have hl : l < 0 := lt_of_le_of_lt hlz hz'
    have : z ^ 2 ≤ l ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_neg hz', abs_of_neg hl]
      linarith)
    linarith [sq_nonneg u]

lemma selection_sq_integrable {P : Measure IntervalObs} [IsProbabilityMeasure P]
    {Z : IntervalObs → ℝ} (hZ : Measurable Z)
    (hsel : ∀ᵐ I ∂P, I.1 ≤ Z I ∧ Z I ≤ I.2) (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    Integrable (fun I => Z I ^ 2) P := by
  have hdom : Integrable (fun I : IntervalObs => I.1 ^ 2 + I.2 ^ 2) P := hL.add hU
  refine hdom.mono' (hZ.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hsel, hlaw] with I hI hlu
  have := sq_le_endpoint_sq hI.1 hI.2 hlu
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z I))] using this

lemma lower_endpoint_mem_variances {P : Measure IntervalObs} [IsProbabilityMeasure P]
    (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    variance (fun I : IntervalObs => I.1) P ∈ selectionVariances P := by
  refine ⟨fun I => I.1, measurable_fst, ?_, ?_, rfl⟩
  · filter_upwards [hlaw] with I hI
    exact ⟨le_rfl, hI⟩
  · exact selection_sq_integrable measurable_fst
      (by filter_upwards [hlaw] with I hI; exact ⟨le_rfl, hI⟩) hlaw hL hU

lemma selectionVariances_nonempty {P : Measure IntervalObs} [IsProbabilityMeasure P]
    (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    (selectionVariances P).Nonempty :=
  ⟨_, lower_endpoint_mem_variances hlaw hL hU⟩

lemma selectionVariances_bddBelow (P : Measure IntervalObs) :
    BddBelow (selectionVariances P) :=
  ⟨0, by
    intro v hv
    rcases hv with ⟨Z, _, _, _, rfl⟩
    exact variance_nonneg Z P⟩

lemma selection_variance_le {P : Measure IntervalObs} [IsProbabilityMeasure P]
    {Z : IntervalObs → ℝ} (hZ : Measurable Z)
    (hsel : ∀ᵐ I ∂P, I.1 ≤ Z I ∧ Z I ≤ I.2) (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    variance Z P ≤ (∫ I, I.1 ^ 2 ∂P) + ∫ I, I.2 ^ 2 ∂P := by
  have hsq := selection_sq_integrable hZ hsel hlaw hL hU
  have hmem : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hsq
  have hvar : variance Z P = (∫ I, Z I ^ 2 ∂P) - (∫ I, Z I ∂P) ^ 2 := by
    simpa using variance_eq_sub hmem
  have hbound : ∫ I, Z I ^ 2 ∂P ≤ ∫ I, I.1 ^ 2 + I.2 ^ 2 ∂P := by
    refine integral_mono_ae hsq (hL.add hU) ?_
    filter_upwards [hsel, hlaw] with I hI hlu
    exact sq_le_endpoint_sq hI.1 hI.2 hlu
  have hsum : ∫ I, I.1 ^ 2 + I.2 ^ 2 ∂P = (∫ I, I.1 ^ 2 ∂P) + ∫ I, I.2 ^ 2 ∂P :=
    integral_add hL hU
  have hnonneg : 0 ≤ (∫ I, Z I ∂P) ^ 2 := sq_nonneg _
  linarith

lemma selectionVariances_bddAbove {P : Measure IntervalObs} [IsProbabilityMeasure P]
    (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    BddAbove (selectionVariances P) := by
  refine ⟨(∫ I, I.1 ^ 2 ∂P) + ∫ I, I.2 ^ 2 ∂P, ?_⟩
  intro v hv
  rcases hv with ⟨Z, hZ, hsel, _, rfl⟩
  exact selection_variance_le hZ hsel hlaw hL hU

lemma lowerVariance_le_lower_endpoint {P : Measure IntervalObs} [IsProbabilityMeasure P]
    (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    lowerVariance P ≤ variance (fun I : IntervalObs => I.1) P :=
  csInf_le (selectionVariances_bddBelow P) (lower_endpoint_mem_variances hlaw hL hU)

lemma lower_endpoint_le_upperVariance {P : Measure IntervalObs} [IsProbabilityMeasure P]
    (hlaw : intervalLaw P)
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) P)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) P) :
    variance (fun I : IntervalObs => I.1) P ≤ upperVariance P :=
  le_csSup (selectionVariances_bddAbove hlaw hL hU) (lower_endpoint_mem_variances hlaw hL hU)

lemma mix_prod {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (PA HA PB : Measure IntervalObs)
    [IsProbabilityMeasure PA] [IsProbabilityMeasure HA] [IsProbabilityMeasure PB] :
    mixMeasure ε (PA.prod PB) (HA.prod PB) = (mixMeasure ε PA HA).prod PB := by
  have h1 : 0 ≤ 1 - ε := by linarith
  simp only [mixMeasure]
  rw [add_prod, prod_smul_left, prod_smul_left]

lemma map_lower_mix {ε a : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (PA : Measure IntervalObs) [IsProbabilityMeasure PA] :
    (mixMeasure ε PA (Measure.dirac (a, a))).map Prod.fst =
      mixMeasure ε (PA.map Prod.fst) (Measure.dirac a) := by
  simp only [mixMeasure]
  rw [Measure.map_add _ _ measurable_fst,
    Measure.map_smul (ENNReal.ofReal (1 - ε)) measurable_fst.aemeasurable,
    Measure.map_smul (ENNReal.ofReal ε) measurable_fst.aemeasurable]
  simp [Measure.map_dirac, measurable_fst]

lemma contaminated_intervalLaw {ε a : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {PA : Measure IntervalObs} [IsProbabilityMeasure PA] (hlaw : intervalLaw PA) :
    intervalLaw (mixMeasure ε PA (Measure.dirac (a, a))) := by
  have hdir : intervalLaw (Measure.dirac (a, a)) := by
    simp [intervalLaw]
  -- A mixture of two laws supported on intervals is supported on intervals.
  rw [intervalLaw]
  have hset : MeasurableSet {I : IntervalObs | I.1 ≤ I.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hPA : PA {I : IntervalObs | I.1 ≤ I.2} = 1 := by
    have := hlaw
    rw [intervalLaw, ae_iff] at this
    have hcompl : PA {I : IntervalObs | ¬ I.1 ≤ I.2} = 0 := this
    have := measure_add_measure_compl (μ := PA) hset
    -- PA univ = 1
    have huniv : PA univ = 1 := measure_univ
    have hsplit : PA {I : IntervalObs | I.1 ≤ I.2} + PA {I : IntervalObs | I.1 ≤ I.2}ᶜ = 1 := by
      simpa [huniv] using this
    have hcompl' : {I : IntervalObs | ¬ I.1 ≤ I.2} = {I : IntervalObs | I.1 ≤ I.2}ᶜ := by
      ext I; simp
    rw [hcompl'] at hcompl
    simpa [hcompl] using hsplit
  have hH : (Measure.dirac (a, a)) {I : IntervalObs | I.1 ≤ I.2} = 1 := by
    simp [Measure.dirac_apply' _ hset]
  rw [ae_iff]
  simp only [mixMeasure, add_apply, smul_apply, smul_eq_mul]
  have hPAc : PA {I : IntervalObs | ¬ I.1 ≤ I.2} = 0 := by
    have hcompl' : {I : IntervalObs | ¬ I.1 ≤ I.2} = {I : IntervalObs | I.1 ≤ I.2}ᶜ := by
      ext I; simp
    rw [hcompl']
    have := measure_add_measure_compl (μ := PA) hset
    have huniv : PA univ = 1 := measure_univ
    have hsplit : PA {I | I.1 ≤ I.2} + PA {I | I.1 ≤ I.2}ᶜ = 1 := by
      simpa [huniv] using this
    rw [hPA] at hsplit
    simpa using hsplit
  have hHc : (Measure.dirac (a, a)) {I : IntervalObs | ¬ I.1 ≤ I.2} = 0 := by
    have hcompl' : {I : IntervalObs | ¬ I.1 ≤ I.2} = {I : IntervalObs | I.1 ≤ I.2}ᶜ := by
      ext I; simp
    rw [hcompl']
    have := measure_add_measure_compl (μ := Measure.dirac (a, a)) hset
    have huniv : (Measure.dirac (a, a)) univ = 1 := measure_univ
    have hsplit : (Measure.dirac (a, a)) {I | I.1 ≤ I.2} +
        (Measure.dirac (a, a)) {I | I.1 ≤ I.2}ᶜ = 1 := by
      simpa [huniv] using this
    rw [hH] at hsplit
    simpa using hsplit
  rw [hPAc, hHc]
  simp

lemma contaminated_endpoint_sq {ε a : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {PA : Measure IntervalObs} [IsProbabilityMeasure PA]
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) PA)
    (hU : Integrable (fun I : IntervalObs => I.2 ^ 2) PA) :
    Integrable (fun I : IntervalObs => I.1 ^ 2) (mixMeasure ε PA (Measure.dirac (a, a))) ∧
      Integrable (fun I : IntervalObs => I.2 ^ 2) (mixMeasure ε PA (Measure.dirac (a, a))) := by
  have hdirL : Integrable (fun I : IntervalObs => I.1 ^ 2) (Measure.dirac (a, a)) :=
    integrable_dirac (by finiteness)
  have hdirU : Integrable (fun I : IntervalObs => I.2 ^ 2) (Measure.dirac (a, a)) :=
    integrable_dirac (by finiteness)
  constructor
  · simp only [mixMeasure]
    exact (hL.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hdirL.smul_measure ENNReal.ofReal_ne_top)
  · simp only [mixMeasure]
    exact (hU.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hdirU.smul_measure ENNReal.ofReal_ne_top)

lemma contaminated_lower_variance {ε a : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {PA : Measure IntervalObs} [IsProbabilityMeasure PA]
    (hL : Integrable (fun I : IntervalObs => I.1 ^ 2) PA)
    (hLint : Integrable (fun I : IntervalObs => I.1) PA) :
    let QA := mixMeasure ε PA (Measure.dirac (a, a))
    variance (fun I : IntervalObs => I.1) QA =
      (1 - ε) * variance (fun I : IntervalObs => I.1) PA +
        ε * (1 - ε) * (a - ∫ I, I.1 ∂PA) ^ 2 := by
  intro QA
  have hprob : IsProbabilityMeasure QA := mixMeasure_isProbability ε hε0 hε1 PA _
  have hmap := map_lower_mix (a := a) hε0 hε1 PA
  have hLsq : Integrable (fun x : ℝ => x ^ 2) (PA.map Prod.fst) := by
    rw [integrable_map_measure (continuous_pow 2).aestronglyMeasurable measurable_fst.aemeasurable]
    exact hL
  have hL1 : Integrable id (PA.map Prod.fst) := by
    rw [integrable_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable]
    simpa using hLint
  have hpush := mixture_variance_push PA (fun I : IntervalObs => I.1) measurable_fst hLint hL ε a hε0 hε1
  have hQmap : QA.map Prod.fst =
      ENNReal.ofReal (1 - ε) • PA.map Prod.fst + ENNReal.ofReal ε • Measure.dirac a := by
    simpa [QA, mixMeasure] using hmap
  have hvarQ : variance (fun I : IntervalObs => I.1) QA =
      ∫ x, x ^ 2 ∂QA.map Prod.fst - (∫ x, x ∂QA.map Prod.fst) ^ 2 := by
    have hsq : Integrable (fun I : IntervalObs => I.1 ^ 2) QA := by
      have hdir : Integrable (fun I : IntervalObs => I.1 ^ 2) (Measure.dirac (a, a)) :=
        integrable_dirac (by finiteness)
      simp only [QA, mixMeasure]
      exact (hL.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hdir.smul_measure ENNReal.ofReal_ne_top)
    have hmem : MemLp (fun I : IntervalObs => I.1) 2 QA :=
      (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).2 hsq
    have := variance_eq_sub (μ := QA) hmem
    -- rewrite the integrals through the pushforward
    have h1 : ∫ I, I.1 ∂QA = ∫ x, x ∂QA.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
    have h2 : ∫ I, I.1 ^ 2 ∂QA = ∫ x, x ^ 2 ∂QA.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    simpa [h1, h2] using this
  have hvarP : variance (fun I : IntervalObs => I.1) PA =
      (∫ I, I.1 ^ 2 ∂PA) - (∫ I, I.1 ∂PA) ^ 2 := by
    have hmem : MemLp (fun I : IntervalObs => I.1) 2 PA :=
      (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).2 hL
    simpa using variance_eq_sub hmem
  have hpush' :
      ∫ x, x ^ 2 ∂QA.map Prod.fst - (∫ x, x ∂QA.map Prod.fst) ^ 2 =
        (1 - ε) * ((∫ I, I.1 ^ 2 ∂PA) - (∫ I, I.1 ∂PA) ^ 2) +
          ε * (1 - ε) * (a - ∫ I, I.1 ∂PA) ^ 2 := by
    simpa [hQmap] using hpush
  rw [hvarQ, hpush', hvarP]

/-- For every contamination weight in `(0,1)`, some far atom makes the lower-endpoint
variance of group `A` strictly larger than the lower variance of group `B`. -/
lemma exists_contaminated_variance_gt
    {PA PB : Measure IntervalObs} [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
    (hlawA : intervalLaw PA) (hlawB : intervalLaw PB)
    (hLA : Integrable (fun I : IntervalObs => I.1 ^ 2) PA)
    (hUA : Integrable (fun I : IntervalObs => I.2 ^ 2) PA)
    (hLB : Integrable (fun I : IntervalObs => I.1 ^ 2) PB)
    (hUB : Integrable (fun I : IntervalObs => I.2 ^ 2) PB)
    (hLint : Integrable (fun I : IntervalObs => I.1) PA)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ a : ℝ,
      lowerVariance PB <
        variance (fun I : IntervalObs => I.1)
          (mixMeasure ε PA (Measure.dirac (a, a))) := by
  have hε0' : 0 ≤ ε := hε0.le
  have hε1' : ε ≤ 1 := hε1.le
  obtain ⟨a, ha⟩ := mixture_variance_unbounded ε (∫ I, I.1 ∂PA) (lowerVariance PB) hε0 hε1
  refine ⟨a, ?_⟩
  have hvar := contaminated_lower_variance (a := a) hε0' hε1' hLA hLint
  have hlow : lowerVariance PB ≤ variance (fun I : IntervalObs => I.1) PB :=
    lowerVariance_le_lower_endpoint hlawB hLB hUB
  have hv : 0 ≤ variance (fun I : IntervalObs => I.1) PA := variance_nonneg _ _
  have hmain : lowerVariance PB <
      (1 - ε) * variance (fun I : IntervalObs => I.1) PA +
        ε * (1 - ε) * (a - ∫ I, I.1 ∂PA) ^ 2 := by
    have : 0 ≤ (1 - ε) * variance (fun I : IntervalObs => I.1) PA :=
      mul_nonneg (by linarith) hv
    linarith
  simpa [hvar] using hmain

/-- Proposition 15. On the model of all product laws of interval observations with finite
endpoint second moments, every level-`α` test of `{V₊(A) > V₋(B)}` has power at most `α`.
The sign of the variance gap at the tested law is not used. -/
theorem variance_null_power_le {n : ℕ}
    (PA PB : Measure IntervalObs) [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
    (hlawA : intervalLaw PA) (hlawB : intervalLaw PB)
    (hLA : Integrable (fun I : IntervalObs => I.1 ^ 2) PA)
    (hUA : Integrable (fun I : IntervalObs => I.2 ^ 2) PA)
    (hLB : Integrable (fun I : IntervalObs => I.1 ^ 2) PB)
    (hUB : Integrable (fun I : IntervalObs => I.2 ^ 2) PB)
    (hLint : Integrable (fun I : IntervalObs => I.1) PA)
    (φ : (Fin n → IntervalObs × IntervalObs) → ℝ)
    (hmeas : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1)
    (α : ℝ)
    (hnull : ∀ QA QB : Measure IntervalObs, IsProbabilityMeasure QA → IsProbabilityMeasure QB →
      intervalLaw QA → intervalLaw QB →
      Integrable (fun I : IntervalObs => I.1 ^ 2) QA →
      Integrable (fun I : IntervalObs => I.2 ^ 2) QA →
      Integrable (fun I : IntervalObs => I.1 ^ 2) QB →
      Integrable (fun I : IntervalObs => I.2 ^ 2) QB →
      lowerVariance QB < upperVariance QA →
        ∫ x, φ x ∂Measure.pi (fun _ : Fin n => QA.prod QB) ≤ α) :
    ∫ x, φ x ∂Measure.pi (fun _ : Fin n => PA.prod PB) ≤ α := by
  let ε : ℕ → ℝ := fun k => 1 / (k + 2 : ℝ)
  have hε0 : ∀ k, 0 ≤ ε k := fun k => by positivity
  have hε1 : ∀ k, ε k < 1 := fun k => by
    have : (1 : ℝ) < k + 2 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact (div_lt_one (by positivity)).2 this
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (k + 2 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  choose a ha using fun k =>
    exists_contaminated_variance_gt hlawA hlawB hLA hUA hLB hUB hLint (hεpos k) (hε1 k)
  let H : ℕ → Measure (IntervalObs × IntervalObs) :=
    fun k => (Measure.dirac (a k, a k)).prod PB
  have hHprob : ∀ k, IsProbabilityMeasure (H k) := fun k => inferInstance
  have hnullk : ∀ k,
      ∫ x, φ x ∂Measure.pi (fun _ => mixMeasure (ε k) (PA.prod PB) (H k)) ≤ α := by
    intro k
    have hQA : IsProbabilityMeasure (mixMeasure (ε k) PA (Measure.dirac (a k, a k))) :=
      mixMeasure_isProbability _ (hε0 k) (le_of_lt (hε1 k)) _ _
    have hlawQ := contaminated_intervalLaw (a := a k) (hε0 k) (le_of_lt (hε1 k)) hlawA
    have hsq := contaminated_endpoint_sq (a := a k) (hε0 k) (le_of_lt (hε1 k)) hLA hUA
    have hupper : variance (fun I : IntervalObs => I.1)
        (mixMeasure (ε k) PA (Measure.dirac (a k, a k))) ≤
          upperVariance (mixMeasure (ε k) PA (Measure.dirac (a k, a k))) :=
      lower_endpoint_le_upperVariance hlawQ hsq.1 hsq.2
    have hgap : lowerVariance PB <
        upperVariance (mixMeasure (ε k) PA (Measure.dirac (a k, a k))) :=
      (ha k).trans_le hupper
    have hprod := mix_prod (hε0 k) (le_of_lt (hε1 k)) PA (Measure.dirac (a k, a k)) PB
    have := hnull (mixMeasure (ε k) PA (Measure.dirac (a k, a k))) PB
      hQA inferInstance hlawQ hlawB hsq.1 hsq.2 hLB hUB hgap
    -- `H k` is the product of the point mass and `PB`, so the mixture is the contaminated product.
    simpa [H, hprod] using this
  exact contamination_nfold n ε hε0 hε1 hlim (PA.prod PB) H φ hmeas h0 h1 α hnullk

/-! ### Two observations decide a negative variance gap on `{0,1}` -/

/-- `1` when the two bits differ, and `0` otherwise. -/
def bitDisagree (x y : Bool) : ℝ := if x = y then 0 else 1

lemma bitDisagree_nonneg (x y : Bool) : 0 ≤ bitDisagree x y := by
  unfold bitDisagree; split_ifs <;> norm_num

lemma bitDisagree_le_one (x y : Bool) : bitDisagree x y ≤ 1 := by
  unfold bitDisagree; split_ifs <;> norm_num

/-- The law of two independent copies of `Bernoulli(a) ⊗ Bernoulli(b)`. -/
noncomputable def twoPairLaw (a b : ℝ) : Measure ((Bool × Bool) × (Bool × Bool)) :=
  ((bernoulliBit a).prod (bernoulliBit b)).prod
    ((bernoulliBit a).prod (bernoulliBit b))

lemma twoPairLaw_isProbability {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : IsProbabilityMeasure (twoPairLaw a b) := by
  haveI : IsProbabilityMeasure (bernoulliBit a) := bernoulliBit_isProbability ha0 ha1
  haveI : IsProbabilityMeasure (bernoulliBit b) := bernoulliBit_isProbability hb0 hb1
  change IsProbabilityMeasure
    (((bernoulliBit a).prod (bernoulliBit b)).prod
      ((bernoulliBit a).prod (bernoulliBit b)))
  infer_instance

/-- `φ = 1/2 + (1/2)(1{B₁ ≠ B₂} − 1{A₁ ≠ A₂})`. -/
def varianceTwoStat (z : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  (1 / 2 : ℝ) + (1 / 2) * (bitDisagree z.1.2 z.2.2 - bitDisagree z.1.1 z.2.1)

lemma varianceTwoStat_nonneg (z : (Bool × Bool) × (Bool × Bool)) :
    0 ≤ varianceTwoStat z := by
  have hA0 := bitDisagree_nonneg z.1.1 z.2.1
  have hA1 := bitDisagree_le_one z.1.1 z.2.1
  have hB0 := bitDisagree_nonneg z.1.2 z.2.2
  have hB1 := bitDisagree_le_one z.1.2 z.2.2
  unfold varianceTwoStat
  linarith

lemma varianceTwoStat_le_one (z : (Bool × Bool) × (Bool × Bool)) :
    varianceTwoStat z ≤ 1 := by
  have hA0 := bitDisagree_nonneg z.1.1 z.2.1
  have hA1 := bitDisagree_le_one z.1.1 z.2.1
  have hB0 := bitDisagree_nonneg z.1.2 z.2.2
  have hB1 := bitDisagree_le_one z.1.2 z.2.2
  unfold varianceTwoStat
  linarith

lemma varianceTwoStat_measurable : Measurable varianceTwoStat :=
  Measurable.of_discrete

lemma varianceTwoStat_integrable {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : Integrable varianceTwoStat (twoPairLaw a b) := by
  haveI := twoPairLaw_isProbability ha0 ha1 hb0 hb1
  exact Integrable.of_bound varianceTwoStat_measurable.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (varianceTwoStat_nonneg z)]
      exact varianceTwoStat_le_one z)

/-- The integral of a function of two independent pairs is the sixteen-cell sum. -/
lemma twoPair_integral {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (f : (Bool × Bool) × (Bool × Bool) → ℝ) :
    ∫ z, f z ∂twoPairLaw a b =
      ∑ x1 : Bool, ∑ y1 : Bool, ∑ x2 : Bool, ∑ y2 : Bool,
        bitProb a x1 * bitProb b y1 * bitProb a x2 * bitProb b y2 *
          f ((x1, y1), (x2, y2)) := by
  haveI : IsProbabilityMeasure (bernoulliBit a) := bernoulliBit_isProbability ha0 ha1
  haveI : IsProbabilityMeasure (bernoulliBit b) := bernoulliBit_isProbability hb0 hb1
  haveI := twoPairLaw_isProbability ha0 ha1 hb0 hb1
  have hint : Integrable f (twoPairLaw a b) :=
    (integrableOn_univ).1 (IntegrableOn.of_finite finite_univ)
  rw [twoPairLaw, integral_prod f hint]
  have hinner (w : Bool × Bool) :
      ∫ z, f (w, z) ∂(bernoulliBit a).prod (bernoulliBit b) =
        ∑ x2 : Bool, ∑ y2 : Bool,
          bitProb a x2 * bitProb b y2 * f (w, (x2, y2)) := by
    have hint2 : Integrable (fun z => f (w, z))
        ((bernoulliBit a).prod (bernoulliBit b)) :=
      (integrableOn_univ).1 (IntegrableOn.of_finite finite_univ)
    rw [integral_prod _ hint2]
    have hy (x : Bool) :
        ∫ y, f (w, (x, y)) ∂bernoulliBit b =
          (1 - b) * f (w, (x, false)) + b * f (w, (x, true)) :=
      integral_bernoulliBit hb0 hb1 (fun y => f (w, (x, y)))
    simp_rw [hy]
    rw [integral_bernoulliBit ha0 ha1]
    simp [bitProb, Fintype.sum_bool]
    ring
  simp_rw [hinner]
  have hintOuter : Integrable
      (fun w : Bool × Bool =>
        ∑ x2 : Bool, ∑ y2 : Bool, bitProb a x2 * bitProb b y2 * f (w, (x2, y2)))
      ((bernoulliBit a).prod (bernoulliBit b)) :=
    (integrableOn_univ).1 (IntegrableOn.of_finite finite_univ)
  rw [integral_prod _ hintOuter]
  have hy (x : Bool) :
      ∫ y, (∑ x2 : Bool, ∑ y2 : Bool,
          bitProb a x2 * bitProb b y2 * f ((x, y), (x2, y2))) ∂bernoulliBit b =
        (1 - b) * (∑ x2 : Bool, ∑ y2 : Bool,
          bitProb a x2 * bitProb b y2 * f ((x, false), (x2, y2))) +
          b * (∑ x2 : Bool, ∑ y2 : Bool,
            bitProb a x2 * bitProb b y2 * f ((x, true), (x2, y2))) :=
    integral_bernoulliBit hb0 hb1 _
  simp_rw [hy]
  rw [integral_bernoulliBit ha0 ha1]
  simp [bitProb, Fintype.sum_bool]
  ring

/-- Expectation of the two-observation statistic: `E[φ] = 1/2 − θ`, with
`θ = a(1−a) − b(1−b)`. -/
theorem variance_two_expectation {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ z, varianceTwoStat z ∂twoPairLaw a b =
      (1 / 2 : ℝ) - (a * (1 - a) - b * (1 - b)) := by
  rw [twoPair_integral ha0 ha1 hb0 hb1]
  simp [varianceTwoStat, bitDisagree, bitProb, Fintype.sum_bool]
  ring

/-- On the open null `θ > 0`, the statistic has expectation strictly below `1/2`. -/
theorem variance_two_null_lt {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hθ : 0 < a * (1 - a) - b * (1 - b)) :
    ∫ z, varianceTwoStat z ∂twoPairLaw a b < 1 / 2 := by
  rw [variance_two_expectation ha0 ha1 hb0 hb1]
  linarith

/-- At the one-observation hull point `(0, 1/2)`, two observations give expectation `3/4`. -/
theorem variance_two_power_three_quarters :
    ∫ z, varianceTwoStat z ∂twoPairLaw 0 (1 / 2) = 3 / 4 := by
  rw [variance_two_expectation (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Padding the two-observation statistic to level `α`. -/
noncomputable def varianceTwoPad (α : ℝ) (z : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  if α ≤ 1 / 2 then (2 * α) * varianceTwoStat z
  else (2 * α - 1) + (2 - 2 * α) * varianceTwoStat z

lemma varianceTwoPad_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : (Bool × Bool) × (Bool × Bool)) : 0 ≤ varianceTwoPad α z := by
  have h0 := varianceTwoStat_nonneg z
  have h1 := varianceTwoStat_le_one z
  unfold varianceTwoPad
  split_ifs with hα
  · exact mul_nonneg (by linarith) h0
  · have : 0 ≤ 2 - 2 * α := by linarith
    nlinarith

lemma varianceTwoPad_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : (Bool × Bool) × (Bool × Bool)) : varianceTwoPad α z ≤ 1 := by
  have h0 := varianceTwoStat_nonneg z
  have h1 := varianceTwoStat_le_one z
  unfold varianceTwoPad
  split_ifs with hα
  · nlinarith
  · nlinarith

lemma varianceTwoPad_measurable (α : ℝ) : Measurable (varianceTwoPad α) :=
  Measurable.of_discrete

lemma varianceTwoPad_integrable {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Integrable (varianceTwoPad α) (twoPairLaw a b) := by
  haveI := twoPairLaw_isProbability ha0 ha1 hb0 hb1
  exact Integrable.of_bound (varianceTwoPad_measurable α).aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (varianceTwoPad_nonneg hα0 hα1 z)]
      exact varianceTwoPad_le_one hα0 hα1 z)

lemma varianceTwoPad_expectation {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ z, varianceTwoPad α z ∂twoPairLaw a b =
      if α ≤ 1 / 2 then (2 * α) * ∫ z, varianceTwoStat z ∂twoPairLaw a b
      else (2 * α - 1) + (2 - 2 * α) * ∫ z, varianceTwoStat z ∂twoPairLaw a b := by
  haveI := twoPairLaw_isProbability ha0 ha1 hb0 hb1
  have hint := varianceTwoStat_integrable ha0 ha1 hb0 hb1
  unfold varianceTwoPad
  split_ifs with hα
  · rw [integral_const_mul]
  · rw [integral_add (integrable_const _) (hint.const_mul _), integral_const,
      integral_const_mul]
    simp

/-- The padded statistic has level at most `α` on `{θ > 0}`. -/
theorem variance_two_pad_level {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hθ : 0 < a * (1 - a) - b * (1 - b)) :
    ∫ z, varianceTwoPad α z ∂twoPairLaw a b ≤ α := by
  have hexp := variance_two_expectation ha0 ha1 hb0 hb1
  have hlt : ∫ z, varianceTwoStat z ∂twoPairLaw a b < 1 / 2 := by
    rw [hexp]; linarith
  rw [varianceTwoPad_expectation hα0 hα1 ha0 ha1 hb0 hb1]
  split_ifs with hα
  · have : (2 * α) * ∫ z, varianceTwoStat z ∂twoPairLaw a b ≤ (2 * α) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (by linarith)
    linarith
  · have hcoef : 0 ≤ 2 - 2 * α := by linarith
    have : (2 - 2 * α) * ∫ z, varianceTwoStat z ∂twoPairLaw a b ≤
        (2 - 2 * α) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) hcoef
    linarith

/-- If `θ < 0`, the padded statistic has power strictly above `α`. -/
theorem variance_two_pad_power {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hθ : a * (1 - a) - b * (1 - b) < 0) :
    α < ∫ z, varianceTwoPad α z ∂twoPairLaw a b := by
  have hexp := variance_two_expectation ha0 ha1 hb0 hb1
  have hgt : (1 / 2 : ℝ) < ∫ z, varianceTwoStat z ∂twoPairLaw a b := by
    rw [hexp]; linarith
  rw [varianceTwoPad_expectation hα0 hα1 ha0 ha1 hb0 hb1]
  split_ifs with hα
  · have : (2 * α) * (1 / 2) < (2 * α) * ∫ z, varianceTwoStat z ∂twoPairLaw a b :=
      mul_lt_mul_of_pos_left hgt (by linarith)
    linarith
  · have hcoef : 0 < 2 - 2 * α := by linarith
    have : (2 - 2 * α) * (1 / 2) <
        (2 - 2 * α) * ∫ z, varianceTwoStat z ∂twoPairLaw a b :=
      mul_lt_mul_of_pos_left hgt hcoef
    linarith

/-- At `(0, 1/2)`, the padded two-observation test has power strictly above `α`. -/
theorem variance_two_pad_power_example {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α < ∫ z, varianceTwoPad α z ∂twoPairLaw 0 (1 / 2) :=
  variance_two_pad_power hα0 hα1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end

end Testability
