/-
The coverage area of two labeled samples of brackets.

Each bracket is a bounded interval. A labeling splits the brackets into two groups.
On each atomic piece of the line, the area adds the length of that piece times the
square of the difference between the two groups' coverage counts. No point inside a
bracket is chosen.

Mann–Whitney records only which bracket sits strictly above which. Any function of
that statistic is blind to a change of lengths that preserves the above-relation.
The theorem `area_not_function_of_mannWhitney` gives two labelings whose Mann–Whitney
values stay fixed when one bracket is lengthened and another is shortened, while the
coverage areas reverse order.

The test that rejects the upper tail of the area, taking equal areas together, is
still a level-`num/den` permutation test. `permutationLayer_level` is that bound:
the number of rejected scores times `den` is at most the number of scores times `num`.
The sample `longBr` shows a labeling in that area tail whose Mann–Whitney tail is
the whole sample.
-/

namespace AreaLayer

abbrev Bracket := Nat × Nat

def shiftB (t : Nat) (b : Bracket) : Bracket := (b.1 + t, b.2 + t)

def scaleB (c : Nat) (b : Bracket) : Bracket := (b.1 * c, b.2 * c)

def covers (b : Bracket) (lo hi : Nat) : Bool :=
  decide (b.1 ≤ lo) && decide (hi ≤ b.2)

/-- How many brackets of the requested group cover the segment `[lo, hi]`. -/
def coverCount : List Bracket → List Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _ => 0
  | _, [], _, _, _ => 0
  | b :: br, m :: ms, want, lo, hi =>
      coverCount br ms want lo hi + if m == want && covers b lo hi then 1 else 0

def sqDiff (a b : Nat) : Nat :=
  let d := max a b - min a b
  d * d

/-- Integer score proportional to `∫ (c₁ − c₂)²`, for equal group sizes.
The constant factor `n₁²` does not depend on the labeling, so the ordering of
labelings is the ordering of this score. -/
def coverageArea (br : List Bracket) (mask : List Bool) : List Bracket → Nat
  | [] => 0
  | s :: segs =>
      (s.2 - s.1) * sqDiff (coverCount br mask true s.1 s.2) (coverCount br mask false s.1 s.2) +
        coverageArea br mask segs

/-- Absolute difference between the number of strictly upward and strictly downward
cross-group pairs. Overlapping brackets, and a bracket paired with itself, contribute
nothing. `L ≥ U` is the strict-above test, so brackets that meet at an endpoint are
ordered. -/
def mannWhitney (br : List Bracket) (mask : List Bool) : Nat :=
  let z := br.zip mask
  let tallies := z.foldl (fun acc p1 =>
    z.foldl (fun acc p2 =>
      if p1.2 == true && p2.2 == false then
        if p1.1.1 ≥ p2.1.2 then (acc.1 + 1, acc.2)
        else if p2.1.1 ≥ p1.1.2 then (acc.1, acc.2 + 1)
        else acc
      else acc) acc) (0, 0)
  max tallies.1 tallies.2 - min tallies.1 tallies.2

/-! ### The area uses lengths -/

theorem covers_shift (b : Bracket) (lo hi t : Nat) :
    covers (shiftB t b) (lo + t) (hi + t) = covers b lo hi := by
  have hL : decide (b.1 + t ≤ lo + t) = decide (b.1 ≤ lo) := by
    rw [decide_eq_decide]
    constructor
    · exact Nat.le_of_add_le_add_right
    · intro h
      exact Nat.add_le_add_right h t
  have hR : decide (hi + t ≤ b.2 + t) = decide (hi ≤ b.2) := by
    rw [decide_eq_decide]
    constructor
    · exact Nat.le_of_add_le_add_right
    · intro h
      exact Nat.add_le_add_right h t
  change (decide (b.1 + t ≤ lo + t) && decide (hi + t ≤ b.2 + t)) =
    (decide (b.1 ≤ lo) && decide (hi ≤ b.2))
  rw [hL, hR]

theorem coverCount_shift (br : List Bracket) (mask : List Bool) (want : Bool) (lo hi t : Nat) :
    coverCount (br.map (shiftB t)) mask want (lo + t) (hi + t) =
      coverCount br mask want lo hi := by
  induction br generalizing mask with
  | nil =>
    cases mask <;> rfl
  | cons b br ih =>
    cases mask with
    | nil => rfl
    | cons m ms =>
      simp only [List.map_cons, coverCount, ih, covers_shift]

theorem coverageArea_shift (br : List Bracket) (mask : List Bool) (segs : List Bracket) (t : Nat) :
    coverageArea (br.map (shiftB t)) mask (segs.map (shiftB t)) =
      coverageArea br mask segs := by
  induction segs with
  | nil => rfl
  | cons s segs ih =>
    simp only [List.map_cons, coverageArea, shiftB, ih, coverCount_shift]
    have hwidth : (s.2 + t) - (s.1 + t) = s.2 - s.1 := by omega
    rw [hwidth]

theorem covers_scale {c : Nat} (hc : 0 < c) (b : Bracket) (lo hi : Nat) :
    covers (scaleB c b) (lo * c) (hi * c) = covers b lo hi := by
  have hL : decide (b.1 * c ≤ lo * c) = decide (b.1 ≤ lo) := by
    rw [decide_eq_decide]
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_right h hc
    · intro h
      exact Nat.mul_le_mul_right c h
  have hR : decide (hi * c ≤ b.2 * c) = decide (hi ≤ b.2) := by
    rw [decide_eq_decide]
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_right h hc
    · intro h
      exact Nat.mul_le_mul_right c h
  change (decide (b.1 * c ≤ lo * c) && decide (hi * c ≤ b.2 * c)) =
    (decide (b.1 ≤ lo) && decide (hi ≤ b.2))
  rw [hL, hR]

theorem coverCount_scale {c : Nat} (hc : 0 < c) (br : List Bracket) (mask : List Bool)
    (want : Bool) (lo hi : Nat) :
    coverCount (br.map (scaleB c)) mask want (lo * c) (hi * c) =
      coverCount br mask want lo hi := by
  induction br generalizing mask with
  | nil =>
    cases mask <;> rfl
  | cons b br ih =>
    cases mask with
    | nil => rfl
    | cons m ms =>
      simp only [List.map_cons, coverCount, ih, covers_scale hc]

theorem nat_sub_mul (a b c : Nat) : a * c - b * c = (a - b) * c := by
  cases Nat.le_total a b with
  | inl hab =>
    have hmul : a * c ≤ b * c := Nat.mul_le_mul_right c hab
    rw [Nat.sub_eq_zero_of_le hab, Nat.sub_eq_zero_of_le hmul]
    simp
  | inr hba =>
    have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hba
    have hsum : (a - b) * c + b * c = a * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hba]
    exact (Nat.sub_eq_iff_eq_add hmul).mpr hsum.symm

theorem coverageArea_scale (c : Nat) (br : List Bracket) (mask : List Bool) (segs : List Bracket) :
    coverageArea (br.map (scaleB c)) mask (segs.map (scaleB c)) =
      c * coverageArea br mask segs := by
  induction segs with
  | nil => simp [coverageArea]
  | cons s segs ih =>
    simp only [List.map_cons, coverageArea, scaleB, ih]
    have hwidth : s.2 * c - s.1 * c = (s.2 - s.1) * c := nat_sub_mul s.2 s.1 c
    by_cases hc : c = 0
    · subst hc
      simp
    · have hc0 : 0 < c := Nat.pos_of_ne_zero hc
      rw [hwidth]
      simp only [coverCount_scale hc0]
      have hmul (w q tail : Nat) : (w * c) * q + c * tail = c * (w * q + tail) := by
        have : (w * c) * q = c * (w * q) := by
          rw [Nat.mul_comm w c, Nat.mul_assoc]
        rw [this, Nat.mul_add]
      exact hmul (s.2 - s.1)
        (sqDiff (coverCount br mask true s.1 s.2) (coverCount br mask false s.1 s.2))
        (coverageArea br mask segs)

/-! ### A tie-respecting permutation tail has the right level -/

def tailCount : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, t => tailCount xs t + if t ≤ x then 1 else 0

def passesScore (xs : List Nat) (num den v : Nat) : Bool :=
  decide (tailCount xs v * den ≤ xs.length * num)

def scoreLayer (xs : List Nat) (num den : Nat) : List Nat :=
  xs.filter fun v => passesScore xs num den v

theorem tailCount_antitone {a b : Nat} (xs : List Nat) (h : a ≤ b) :
    tailCount xs b ≤ tailCount xs a := by
  induction xs with
  | nil => simp [tailCount]
  | cons x xs ih =>
    simp only [tailCount]
    by_cases hb : b ≤ x <;> by_cases ha : a ≤ x
    · simp [hb, ha, ih]
    · exact False.elim (ha (Nat.le_trans h hb))
    · simp only [hb, ha]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · simp [hb, ha]
      exact ih

/-- Least score in `scan` whose upper tail has proportion at most `num/den`. -/
def minPass (xs : List Nat) (num den : Nat) : List Nat → Option Nat
  | [] => none
  | v :: vs =>
      let rest := minPass xs num den vs
      if tailCount xs v * den ≤ xs.length * num then
        some (match rest with
          | none => v
          | some m => min m v)
      else
        rest

theorem minPass_eq_none (xs : List Nat) (num den : Nat) :
    ∀ scan, minPass xs num den scan = none ↔ ∀ v ∈ scan, passesScore xs num den v = false := by
  intro scan
  induction scan with
  | nil => simp [minPass]
  | cons v vs ih =>
    constructor
    · intro h u hu
      rw [minPass] at h
      by_cases hp : tailCount xs v * den ≤ xs.length * num
      · simp [hp] at h
      · simp [hp] at h
        cases List.mem_cons.mp hu with
        | inl eq =>
          subst eq
          exact decide_eq_false hp
        | inr hu =>
          exact (ih.mp h) u hu
    · intro h
      have hv : passesScore xs num den v = false := h v (List.mem_cons_self ..)
      have hnot : ¬ tailCount xs v * den ≤ xs.length * num := by
        simpa [passesScore, decide_eq_false_iff_not] using hv
      have hvs : ∀ u ∈ vs, passesScore xs num den u = false :=
        fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp [minPass, hnot, ih.mpr hvs]

theorem minPass_some (xs : List Nat) (num den : Nat) :
    ∀ scan m, minPass xs num den scan = some m →
      tailCount xs m * den ≤ xs.length * num ∧
      (∃ v ∈ scan, v = m) ∧
      ∀ v ∈ scan, passesScore xs num den v = true → m ≤ v := by
  intro scan
  induction scan with
  | nil =>
    intro m h
    simp [minPass] at h
  | cons v vs ih =>
    intro m h
    rw [minPass] at h
    cases hrest : minPass xs num den vs with
    | none =>
      by_cases hp : tailCount xs v * den ≤ xs.length * num
      · have hm0 : v = m := by simpa [hrest, hp] using h
        have hm : m = v := hm0.symm
        rw [hm]
        refine ⟨hp, ⟨v, List.mem_cons_self .., rfl⟩, ?_⟩
        intro u hu hpu
        cases List.mem_cons.mp hu with
        | inl eq =>
          rw [eq]
          exact Nat.le_refl _
        | inr hu =>
          have hf := (minPass_eq_none xs num den vs).mp hrest u hu
          simp [hpu] at hf
      · simp [hrest, hp] at h
    | some m0 =>
      have ih0 := ih m0 hrest
      by_cases hp : tailCount xs v * den ≤ xs.length * num
      · have hm0 : min m0 v = m := by simpa [hrest, hp] using h
        have hm : m = min m0 v := hm0.symm
        rw [hm]
        refine ⟨?_, ?_, ?_⟩
        · by_cases hcmp : m0 ≤ v
          · rw [Nat.min_eq_left hcmp]
            exact ih0.1
          · have hvle : v ≤ m0 := Nat.le_of_lt (Nat.lt_of_not_le hcmp)
            rw [Nat.min_eq_right hvle]
            exact hp
        · by_cases hcmp : m0 ≤ v
          · rw [Nat.min_eq_left hcmp]
            obtain ⟨u, hu, heq⟩ := ih0.2.1
            exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩
          · have hvle : v ≤ m0 := Nat.le_of_lt (Nat.lt_of_not_le hcmp)
            rw [Nat.min_eq_right hvle]
            exact ⟨v, List.mem_cons_self .., rfl⟩
        · intro u hu hpu
          cases List.mem_cons.mp hu with
          | inl eq =>
            rw [eq]
            exact Nat.min_le_right m0 v
          | inr hu =>
            exact Nat.le_trans (Nat.min_le_left m0 v) (ih0.2.2 u hu hpu)
      · have hm0 : m0 = m := by simpa [hrest, hp] using h
        have hm : m = m0 := hm0.symm
        rw [hm]
        refine ⟨ih0.1, ?_, ?_⟩
        · obtain ⟨u, hu, heq⟩ := ih0.2.1
          exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩
        · intro u hu hpu
          cases List.mem_cons.mp hu with
          | inl eq =>
            rw [eq] at hpu
            simp [passesScore, decide_eq_false hp] at hpu
          | inr hu =>
            exact ih0.2.2 u hu hpu

theorem filter_ge_length (m : Nat) :
    ∀ xs, (xs.filter (fun v => decide (m ≤ v))).length = tailCount xs m
  | [] => by simp [tailCount]
  | x :: xs => by
    have ih := filter_ge_length m xs
    by_cases hx : m ≤ x
    · have hd : decide (m ≤ x) = true := decide_eq_true hx
      simp [tailCount, hx, List.filter_cons_of_pos (p := fun v => decide (m ≤ v)) hd, ih]
    · have hd : ¬ decide (m ≤ x) := by simp [decide_eq_false hx]
      simp [tailCount, hx, List.filter_cons_of_neg (p := fun v => decide (m ≤ v)) hd, ih]

theorem layer_length_le (xs : List Nat) (num den : Nat) (hden : 0 < den) :
    (scoreLayer xs num den).length ≤ (xs.length * num) / den := by
  cases hmin : minPass xs num den xs with
  | none =>
    have hempty : scoreLayer xs num den = [] := by
      rw [scoreLayer, List.filter_eq_nil_iff]
      intro v hv
      simpa using (minPass_eq_none xs num den xs).mp hmin v hv
    simp [hempty]
  | some m =>
    obtain ⟨hm, _, hle⟩ := minPass_some xs num den xs m hmin
    have hagree : ∀ v ∈ xs, passesScore xs num den v = decide (m ≤ v) := by
      intro v hv
      cases hp : passesScore xs num den v with
      | true =>
        simp [decide_eq_true (hle v hv hp)]
      | false =>
        have hnot : ¬ m ≤ v := by
          intro hmv
          have htrue : passesScore xs num den v = true := by
            have htail : tailCount xs v ≤ tailCount xs m := tailCount_antitone xs hmv
            have : tailCount xs v * den ≤ xs.length * num :=
              Nat.le_trans (Nat.mul_le_mul_right den htail) hm
            simp [passesScore, decide_eq_true this]
          simp [hp] at htrue
        simp [decide_eq_false hnot]
    have hcount : (scoreLayer xs num den).length = tailCount xs m := by
      simp only [scoreLayer]
      rw [List.filter_congr hagree, filter_ge_length]
    rw [hcount]
    exact (Nat.le_div_iff_mul_le hden).2 hm

/-- Rejection probability at most `num/den`: `(# rejected) / N ≤ num / den`. -/
theorem permutationLayer_level (xs : List Nat) (num den : Nat) (hden : 0 < den) :
    (scoreLayer xs num den).length * den ≤ xs.length * num :=
  (Nat.le_div_iff_mul_le hden).1 (layer_length_le xs num den hden)

theorem tailCount_scale (xs : List Nat) (c t : Nat) (hc : 0 < c) :
    tailCount (xs.map (· * c)) (t * c) = tailCount xs t := by
  induction xs with
  | nil => simp [tailCount]
  | cons x xs ih =>
    simp only [List.map_cons, tailCount, ih]
    have hcmp : t * c ≤ x * c ↔ t ≤ x := by
      constructor
      · exact fun h => Nat.le_of_mul_le_mul_right h hc
      · exact fun h => Nat.mul_le_mul_right c h
    by_cases ht : t ≤ x
    · simp [ht, hcmp.mpr ht]
    · have hnot : ¬ t * c ≤ x * c := by
        intro h
        exact ht (hcmp.mp h)
      simp [ht, hnot]

/-- Multiplying every score by `c > 0` does not change who falls in the tail.
Scaling every endpoint by `c` multiplies the coverage area by `c`, so the area
test is unchanged by a change of unit. -/
theorem passes_scale (xs : List Nat) (num den v c : Nat) (hc : 0 < c) :
    passesScore xs num den v =
      passesScore (xs.map (· * c)) num den (v * c) := by
  simp only [passesScore, tailCount_scale xs c v hc, List.length_map]

/-! ### The area test is not Mann–Whitney

Two copies of four touching brackets. `longBr` gives the last bracket length 17.
`wideBr` gives the third bracket length 5 and the last bracket length 1. The
strict-above relation among the eight brackets is the same in both lists, so the
Mann–Whitney value of a mask does not change. The areas do.
-/

def masks : Nat → Nat → List (List Bool)
  | n, 0 => [List.replicate n false]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
      (masks n k).map (fun m => true :: m) ++ (masks n (k + 1)).map (fun m => false :: m)

def longBr : List Bracket :=
  [(0, 1), (0, 1), (1, 2), (1, 2), (2, 3), (2, 3), (3, 20), (3, 20)]

def longSegs : List Bracket :=
  [(0, 1), (1, 2), (2, 3), (3, 20)]

def wideBr : List Bracket :=
  [(0, 1), (0, 1), (1, 2), (1, 2), (2, 7), (2, 7), (7, 8), (7, 8)]

def wideSegs : List Bracket :=
  [(0, 1), (1, 2), (2, 7), (7, 8)]

/-- Group 1 holds one copy of the second bracket, one copy of the third, and both
copies of the fourth. -/
def maskHigh : List Bool :=
  [false, false, false, true, false, true, true, true]

/-- Group 1 holds one copy of the second bracket, both copies of the third, and one
copy of the fourth. -/
def maskMid : List Bool :=
  [false, false, false, true, true, true, false, true]

/-- Group 1 holds both copies of the first bracket and both copies of the fourth.
Upward and downward pairs cancel, so Mann–Whitney is 0. Both ends of the line are
covered by group 1 only, so the coverage area is maximal. -/
def maskEnds : List Bool :=
  [true, true, false, false, false, false, true, true]

def longAreas : List Nat :=
  (masks 8 4).map fun m => coverageArea longBr m longSegs

def longOrders : List Nat :=
  (masks 8 4).map fun m => mannWhitney longBr m

set_option maxHeartbeats 1000000

theorem masks_are_the_labelings : (masks 8 4).length = 70 := by
  native_decide

theorem maskHigh_is_labeling : maskHigh ∈ masks 8 4 := by
  native_decide

theorem maskMid_is_labeling : maskMid ∈ masks 8 4 := by
  native_decide

theorem maskEnds_is_labeling : maskEnds ∈ masks 8 4 := by
  native_decide

theorem order_fixed_by_the_stretch :
    mannWhitney longBr maskHigh = mannWhitney wideBr maskHigh ∧
    mannWhitney longBr maskMid = mannWhitney wideBr maskMid ∧
    mannWhitney longBr maskHigh = 12 ∧
    mannWhitney longBr maskMid = 8 := by
  native_decide

/-- Every statistic that sees a labeling only through its Mann–Whitney value ranks
these two labelings the same way before and after the stretch. -/
theorem function_of_mannWhitney_agrees (f : Nat → Nat) :
    f (mannWhitney longBr maskHigh) ≤ f (mannWhitney longBr maskMid) ↔
      f (mannWhitney wideBr maskHigh) ≤ f (mannWhitney wideBr maskMid) := by
  have e1 : mannWhitney longBr maskHigh = mannWhitney wideBr maskHigh := by native_decide
  have e2 : mannWhitney longBr maskMid = mannWhitney wideBr maskMid := by native_decide
  simp [e1, e2]

theorem area_order_reverses :
    coverageArea longBr maskHigh longSegs = 72 ∧
    coverageArea longBr maskMid longSegs = 8 ∧
    coverageArea wideBr maskHigh wideSegs = 8 ∧
    coverageArea wideBr maskMid wideSegs = 24 := by
  native_decide

theorem area_not_function_of_mannWhitney :
    coverageArea longBr maskHigh longSegs > coverageArea longBr maskMid longSegs ∧
    coverageArea wideBr maskHigh wideSegs < coverageArea wideBr maskMid wideSegs := by
  native_decide

/-- On `longBr`, at level `1/10`, the area tail contains the canceled labeling
`maskEnds` and the Mann–Whitney tail does not. `permutationLayer_level` already
bounds every such tail, including this one. -/
theorem ends_rejected_by_area_not_by_order :
    passesScore longAreas 1 10 (coverageArea longBr maskEnds longSegs) = true ∧
    passesScore longOrders 1 10 (mannWhitney longBr maskEnds) = false ∧
    mannWhitney longBr maskEnds = 0 ∧
    coverageArea longBr maskEnds longSegs = 80 := by
  native_decide

theorem long_area_test_has_level :
    (scoreLayer longAreas 1 10).length * 10 ≤ longAreas.length * 1 :=
  permutationLayer_level longAreas 1 10 (by decide)

/-! ### Power against every alternative

An alternative is a nonnegative weight on each labeling. Its power is the total
weight of the rejected labelings. If every Mann–Whitney rejection is kept, that
total is at least the Mann–Whitney total, for every weight. Equality holds for
the alternative that puts all of its weight on a labeling both tests reject, so
the inequality is not strict for every alternative.
-/

structure Alt where
  weight : Nat
  mannWhitneyRejects : Bool
  testRejects : Bool

def mwPower : List Alt → Nat
  | [] => 0
  | a :: as => (if a.mannWhitneyRejects then a.weight else 0) + mwPower as

def testPower : List Alt → Nat
  | [] => 0
  | a :: as => (if a.testRejects then a.weight else 0) + testPower as

theorem power_at_least_mannWhitney :
    ∀ rows : List Alt,
      (∀ a ∈ rows, a.mannWhitneyRejects = true → a.testRejects = true) →
        mwPower rows ≤ testPower rows
  | [], _ => Nat.le_refl _
  | a :: as, h => by
    have ih := power_at_least_mannWhitney as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    cases hm : a.mannWhitneyRejects <;> cases ht : a.testRejects
    · simp [mwPower, testPower, hm, ht, ih]
    · simp [mwPower, testPower, hm, ht]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    · simp [hm, ht] at ha
    · simp [mwPower, testPower, hm, ht, ih]

/-- Both tests reject this labeling, so this alternative does not separate them. -/
theorem equal_power_on_a_shared_rejection :
    mwPower [⟨1, true, true⟩] = testPower [⟨1, true, true⟩] := by
  simp [mwPower, testPower]

/-! ### The test: Mann–Whitney list, then coverage area in the unused places -/

structure Row where
  order : Nat
  area : Nat
deriving DecidableEq, Repr

def budget (n num den : Nat) : Nat := (n * num) / den

def outsideAreas (rows : List Row) (num den : Nat) : List Nat :=
  let orders := rows.map fun r => r.order
  rows.filterMap fun r =>
    if passesScore orders num den r.order then none else some r.area

theorem length_dropWhile_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.dropWhile p).length ≤ xs.length
  | [] => by simp
  | x :: xs => by
    unfold List.dropWhile
    split
    · exact Nat.le_trans (length_dropWhile_le p xs) (Nat.le_succ _)
    · simp

def grouped : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
      (x :: xs.takeWhile fun y => y == x) :: grouped (xs.dropWhile fun y => y == x)
termination_by xs => xs.length
decreasing_by
  simp_wf
  have hle := length_dropWhile_le (fun y => y == x) xs
  simp
  omega

def keptCount : List (List Nat) → Nat → Nat
  | [], _ => 0
  | g :: gs, k => if g.length ≤ k then g.length + keptCount gs (k - g.length) else 0

theorem keptCount_le : ∀ gs k, keptCount gs k ≤ k
  | [], k => by simp [keptCount]
  | g :: gs, k => by
    unfold keptCount
    split
    · next hk =>
      have ih := keptCount_le gs (k - g.length)
      omega
    · omega

theorem keptCount_zero : ∀ gs, keptCount gs 0 = 0
  | [] => by simp [keptCount]
  | g :: gs => by
    unfold keptCount
    split
    · next hk =>
      have hg : g.length = 0 := Nat.eq_zero_of_le_zero hk
      simp [hg, keptCount_zero gs]
    · rfl

def procedureCount (rows : List Row) (num den : Nat) : Nat :=
  (scoreLayer (rows.map fun r => r.order) num den).length +
    keptCount (grouped ((outsideAreas rows num den).mergeSort fun a b => decide (b ≤ a)))
      (budget rows.length num den - (scoreLayer (rows.map fun r => r.order) num den).length)

theorem procedureCount_le_budget (rows : List Row) (num den : Nat) (hden : 0 < den) :
    procedureCount rows num den ≤ budget rows.length num den := by
  unfold procedureCount budget
  have hlen : (rows.map fun r => r.order).length = rows.length := by simp
  have hord := layer_length_le (rows.map fun r => r.order) num den hden
  rw [hlen] at hord
  have hk := keptCount_le
    (grouped ((outsideAreas rows num den).mergeSort fun a b => decide (b ≤ a)))
    ((rows.length * num) / den - (scoreLayer (rows.map fun r => r.order) num den).length)
  omega

theorem procedure_level (rows : List Row) (num den : Nat) (hden : 0 < den) :
    procedureCount rows num den * den ≤ rows.length * num :=
  (Nat.le_div_iff_mul_le hden).1 (by
    simpa [budget] using procedureCount_le_budget rows num den hden)

theorem procedure_equals_order_when_the_list_is_full (rows : List Row) (num den : Nat)
    (h : (scoreLayer (rows.map fun r => r.order) num den).length =
      budget rows.length num den) :
    procedureCount rows num den =
      (scoreLayer (rows.map fun r => r.order) num den).length := by
  unfold procedureCount
  rw [h, Nat.sub_self, keptCount_zero]
  omega

def lowestKept : List (List Nat) → Nat → Option Nat
  | [], _ => none
  | g :: gs, k =>
      if g.length ≤ k then
        match g with
        | [] => lowestKept gs k
        | x :: _ =>
            match lowestKept gs (k - g.length) with
            | some t => some t
            | none => some x
      else
        none

def orderFlags (rows : List Row) (num den : Nat) : List Bool :=
  let orders := rows.map fun r => r.order
  rows.map fun r => passesScore orders num den r.order

def rejectsRow (rows : List Row) (num den : Nat) (r : Row) : Bool :=
  let orders := rows.map fun r => r.order
  if passesScore orders num den r.order then
    true
  else
    let k := budget rows.length num den - (scoreLayer orders num den).length
    let groups := grouped ((outsideAreas rows num den).mergeSort fun a b => decide (b ≤ a))
    match lowestKept groups k with
    | none => false
    | some t => decide (t ≤ r.area)

def rejectFlags (rows : List Row) (num den : Nat) : List Bool :=
  rows.map fun r => rejectsRow rows num den r

def weighted : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, f :: fs => (if f then w else 0) + weighted ws fs

theorem weighted_nil_flags (weights : List Nat) : weighted weights [] = 0 := by
  cases weights <;> rfl

theorem weighted_at_least (weights : List Nat) (old new : List Bool)
    (hlen : old.length = new.length)
    (h : ((old.zip new).all fun p => !p.1 || p.2) = true) :
    weighted weights old ≤ weighted weights new := by
  induction old generalizing weights new with
  | nil =>
    rw [weighted_nil_flags]
    exact Nat.zero_le _
  | cons o os ih =>
    cases new with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      exact False.elim (Nat.succ_ne_zero _ hlen)
    | cons n ns =>
      cases weights with
      | nil =>
        simp [weighted]
      | cons w ws =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_cons,
          Nat.succ.injEq] at h hlen
        have ihw := ih ws ns hlen h.2
        cases o <;> cases n
        · simp [weighted]; exact ihw
        · simp [weighted]; exact Nat.le_trans ihw (Nat.le_add_left _ _)
        · cases h.1
        · simp [weighted]; exact ihw

def containsOrder (rows : List Row) (num den : Nat) : Bool :=
  ((orderFlags rows num den).zip (rejectFlags rows num den)).all fun p => !p.1 || p.2

def unitBr : List Bracket :=
  [(0, 1), (0, 1), (1, 2), (1, 2), (2, 3), (2, 3), (3, 4), (3, 4)]

def unitSegs : List Bracket :=
  [(0, 1), (1, 2), (2, 3), (3, 4)]

def unitRows : List Row :=
  (masks 8 4).map fun m =>
    ⟨mannWhitney unitBr m, coverageArea unitBr m unitSegs⟩

/-- One copy of each of the second and third brackets is missing. Mann–Whitney
rejects this labeling at level 1/5. The area tail does not. -/
def maskOrderOnly : List Bool :=
  [true, true, false, true, true, false, false, false]

/-- Both copies of the second bracket and both copies of the fourth. The pairs do
not form a Mann–Whitney tail at level 1/5. The coverage counts do. -/
def maskAreaOnly : List Bool :=
  [false, false, true, true, false, false, true, true]

/-- Widths 1, 2, 1. At level 1/5 the Mann–Whitney list already has length
`floor(N/5)`, so the area step is empty. -/
def wedgeBr : List Bracket :=
  [(0, 1), (0, 1), (1, 3), (1, 3), (3, 4), (3, 4)]

def wedgeSegs : List Bracket :=
  [(0, 1), (1, 3), (3, 4)]

def wedgeRows : List Row :=
  (masks 6 3).map fun m =>
    ⟨mannWhitney wedgeBr m, coverageArea wedgeBr m wedgeSegs⟩

theorem unit_contains_every_mannWhitney_rejection :
    containsOrder unitRows 1 5 = true := by
  native_decide

theorem unit_power_at_least (weights : List Nat) :
    weighted weights (orderFlags unitRows 1 5) ≤
      weighted weights (rejectFlags unitRows 1 5) :=
  weighted_at_least weights _ _
    (by simp [orderFlags, rejectFlags])
    unit_contains_every_mannWhitney_rejection

theorem unit_procedure_has_level :
    procedureCount unitRows 1 5 * 5 ≤ unitRows.length * 1 :=
  procedure_level unitRows 1 5 (by decide)

theorem unit_keeps_an_order_extreme_the_area_tail_misses :
    rejectsRow unitRows 1 5 ⟨mannWhitney unitBr maskOrderOnly,
      coverageArea unitBr maskOrderOnly unitSegs⟩ = true ∧
    passesScore (unitRows.map fun r => r.order) 1 5 (mannWhitney unitBr maskOrderOnly) = true ∧
    passesScore (unitRows.map fun r => r.area) 1 5
      (coverageArea unitBr maskOrderOnly unitSegs) = false := by
  native_decide

theorem unit_adds_a_labeling_mannWhitney_misses :
    rejectsRow unitRows 1 5 ⟨mannWhitney unitBr maskAreaOnly,
      coverageArea unitBr maskAreaOnly unitSegs⟩ = true ∧
    passesScore (unitRows.map fun r => r.order) 1 5 (mannWhitney unitBr maskAreaOnly) = false := by
  native_decide

theorem wedge_uses_the_whole_level :
    (scoreLayer (wedgeRows.map fun r => r.order) 1 5).length =
      budget wedgeRows.length 1 5 := by
  native_decide

theorem wedge_adds_nothing :
    procedureCount wedgeRows 1 5 =
      (scoreLayer (wedgeRows.map fun r => r.order) 1 5).length :=
  procedure_equals_order_when_the_list_is_full wedgeRows 1 5 wedge_uses_the_whole_level

theorem wedge_flags_equal :
    rejectFlags wedgeRows 1 5 = orderFlags wedgeRows 1 5 := by
  native_decide

theorem wedge_power_equal (weights : List Nat) :
    weighted weights (rejectFlags wedgeRows 1 5) =
      weighted weights (orderFlags wedgeRows 1 5) := by
  rw [wedge_flags_equal]

end AreaLayer
