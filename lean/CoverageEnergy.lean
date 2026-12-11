import AreaLayer

/-
The reportable test is the permutation tail of one statistic: the squared
L² distance between the two coverage functions,

  D = Σ widthₖ (count₁ₖ − count₂ₖ)².

On the natural numbers the parallelogram law has no extra solutions, so any
segment-additive Hilbertian discrepancy of the coverage counts is a constant
multiple of D. The constant does not change the permutation p-value.

The rejection region {assignments : p(D) ≤ α} grows as α grows, so
p = inf{α : reject} is a p-value. `AreaLayer.area_not_function_of_mannWhitney`
is the companion fact that D is not a function of the Mann–Whitney statistic.
-/

namespace CoverageEnergy

open AreaLayer

def natDist (m n : Nat) : Nat := (m - n) + (n - m)

/-- A discrepancy of one coordinate is Hilbertian when it satisfies the
parallelogram law in every pair of coverage counts. -/
def Parallelogram (f : Nat → Nat) : Prop :=
  ∀ m n, f (m + n) + f (natDist m n) = 2 * f m + 2 * f n

theorem para_zero {f : Nat → Nat} (h : Parallelogram f) : f 0 = 0 := by
  have he : f 0 + f 0 = 2 * f 0 + 2 * f 0 := by simpa [natDist] using h 0 0
  cases hf : f 0 with
  | zero => rfl
  | succ k =>
    rw [hf] at he
    omega

theorem sq_succ (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc,
    Nat.add_assoc (k * k) k k, ← Nat.two_mul k]

theorem square_step (m : Nat) :
    2 * ((m + 1) * (m + 1)) + 2 - m * m = (m + 2) * (m + 2) := by
  have hsq := sq_succ m
  have hnext := sq_succ (m + 1)
  rw [hsq, hnext, hsq, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add]
  rw [Nat.two_mul (m * m), ← Nat.mul_assoc 2 2 m]
  rw [Nat.add_assoc (m * m) (m * m) (2 * 2 * m),
    Nat.add_assoc (m * m) (m * m + 2 * 2 * m) 2,
    Nat.add_assoc (m * m) (m * m + 2 * 2 * m + 2) 2, Nat.add_sub_cancel_left]
  rw [Nat.mul_assoc, Nat.two_mul (2 * m), Nat.mul_one]
  rw [Nat.add_assoc (m * m + (2 * m + 2 * m)) 2 2, show 2 + 2 = 4 by decide]
  rw [Nat.add_assoc (m * m + 2 * m) 1 (2 * m + 2), Nat.add_left_comm 1 (2 * m) 2,
    show 1 + 2 = 3 by decide, Nat.add_assoc (m * m + 2 * m) (2 * m + 3) 1,
    Nat.add_assoc (2 * m) 3 1, show 3 + 1 = 4 by decide,
    Nat.add_assoc (m * m) (2 * m + 2 * m) 4, Nat.add_assoc (2 * m) (2 * m) 4,
    Nat.add_assoc (m * m) (2 * m) (2 * m + 4)]

theorem para_square {f : Nat → Nat} (h : Parallelogram f) :
    ∀ n, f n = n * n * f 1
  | 0 => by simpa using para_zero h
  | 1 => by simp
  | m + 2 => by
      have ih1 := para_square h (m + 1)
      have ih0 := para_square h m
      have he := h (m + 1) 1
      have hd : natDist (m + 1) 1 = m := by simp [natDist]
      rw [hd] at he
      have hle : f m ≤ 2 * f (m + 1) + 2 * f 1 := by
        rw [← he]
        exact Nat.le_add_left _ _
      have hf : f (m + 2) = 2 * f (m + 1) + 2 * f 1 - f m :=
        ((Nat.sub_eq_iff_eq_add hle).mpr he.symm).symm
      rw [hf, ih1, ih0]
      have hmul : 2 * ((m + 1) * (m + 1) * f 1) + 2 * f 1 =
          (2 * ((m + 1) * (m + 1)) + 2) * f 1 := by
        rw [Nat.add_mul (2 * ((m + 1) * (m + 1))) 2 (f 1),
          ← Nat.mul_assoc 2 ((m + 1) * (m + 1)) (f 1)]
      rw [hmul, nat_sub_mul (2 * ((m + 1) * (m + 1)) + 2) (m * m) (f 1), square_step m,
        Nat.mul_assoc]
termination_by n => n

def segmentSum (f : Nat → Nat) (widths diffs : List Nat) : Nat :=
  match widths, diffs with
  | [], _ => 0
  | _, [] => 0
  | w :: ws, d :: ds => w * f d + segmentSum f ws ds

def coverageSquare (widths diffs : List Nat) : Nat :=
  match widths, diffs with
  | [], _ => 0
  | _, [] => 0
  | w :: ws, d :: ds => w * d * d + coverageSquare ws ds

theorem segmentSum_eq_square {f : Nat → Nat} (h : Parallelogram f) :
    ∀ widths diffs, segmentSum f widths diffs = f 1 * coverageSquare widths diffs
  | [], _ => by simp [segmentSum, coverageSquare]
  | _ :: _, [] => by simp [segmentSum, coverageSquare]
  | w :: ws, d :: ds => by
      simp only [segmentSum, coverageSquare, para_square h d, segmentSum_eq_square h ws ds,
        Nat.mul_add]
      ac_rfl

/-- A larger level keeps every rejection of a smaller level. -/
theorem rejection_grows (xs : List Nat) (v num₁ den₁ num₂ den₂ : Nat)
    (hden₁ : 0 < den₁)
    (hα : num₁ * den₂ ≤ num₂ * den₁)
    (hp : passesScore xs num₁ den₁ v = true) :
    passesScore xs num₂ den₂ v = true := by
  simp only [passesScore, decide_eq_true_eq] at hp ⊢
  have hmul : tailCount xs v * den₁ * den₂ ≤ xs.length * num₂ * den₁ := by
    have h1 : tailCount xs v * den₁ * den₂ ≤ xs.length * num₁ * den₂ :=
      Nat.mul_le_mul_right den₂ hp
    have h2 : xs.length * num₁ * den₂ ≤ xs.length * num₂ * den₁ := by
      calc
        xs.length * num₁ * den₂ = xs.length * (num₁ * den₂) := by rw [Nat.mul_assoc]
        _ ≤ xs.length * (num₂ * den₁) := Nat.mul_le_mul_left _ hα
        _ = xs.length * num₂ * den₁ := by rw [Nat.mul_assoc]
    exact Nat.le_trans h1 h2
  have hre : (tailCount xs v * den₂) * den₁ ≤ (xs.length * num₂) * den₁ := by
    calc
      (tailCount xs v * den₂) * den₁ = tailCount xs v * den₁ * den₂ := by
        rw [Nat.mul_assoc, Nat.mul_comm den₂ den₁, ← Nat.mul_assoc]
      _ ≤ xs.length * num₂ * den₁ := hmul
      _ = (xs.length * num₂) * den₁ := by rw [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hre hden₁

end CoverageEnergy
