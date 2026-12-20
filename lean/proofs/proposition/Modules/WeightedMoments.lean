import Mathlib

open scoped BigOperators

namespace PauliHierarchy

noncomputable def stepTwoProduct (base : ℝ) (length : ℕ) : ℝ :=
  ∏ index ∈ Finset.range length, (base + 2 * (index : ℝ))

theorem stepTwoProduct_succ (base : ℝ) (length : ℕ) :
    stepTwoProduct base (length + 1) = stepTwoProduct base length * (base + 2 * (length : ℝ)) := by
  exact Finset.prod_range_succ _ _

theorem stepTwoProduct_shift (base : ℝ) (length : ℕ) :
    stepTwoProduct base (length + 1) = base * stepTwoProduct (base + 2) length := by
  unfold stepTwoProduct
  rw [Finset.prod_range_succ', Nat.cast_zero, mul_zero, add_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

theorem stepTwoProduct_pos {base : ℝ} (h : 0 < base) (length : ℕ) :
    0 < stepTwoProduct base length := by
  apply Finset.prod_pos
  intro i _
  positivity

noncomputable def weightedEvenMoment (weight : ℝ) (time x y z : ℕ) : ℝ :=
  (stepTwoProduct (weight + 1) time * stepTwoProduct 1 x * stepTwoProduct 1 y * stepTwoProduct 1 z) /
    stepTwoProduct (weight + 4) (time + x + y + z)

theorem weightedEvenMoment_shift (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    weightedEvenMoment a q x y z * ((a + 4) * (a + 1 + 2 * (q : ℝ))) =
      weightedEvenMoment (a + 2) q x y z * ((a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) * (a + 1)) := by
  let s := q + x + y + z
  have htop : stepTwoProduct (a + 1) q * (a + 1 + 2 * (q : ℝ)) =
      (a + 1) * stepTwoProduct (a + 2 + 1) q := by
    rw [← stepTwoProduct_succ, stepTwoProduct_shift]
    congr 2
    ring
  have hbottom : stepTwoProduct (a + 4) s * (a + 4 + 2 * (s : ℝ)) =
      (a + 4) * stepTwoProduct (a + 2 + 4) s := by
    rw [← stepTwoProduct_succ, stepTwoProduct_shift]
    congr 2
    ring
  have hB : stepTwoProduct (a + 4) s ≠ 0 := (stepTwoProduct_pos (by linarith) _).ne'
  have hC : stepTwoProduct (a + 2 + 4) s ≠ 0 := (stepTwoProduct_pos (by linarith) _).ne'
  unfold weightedEvenMoment
  change (_ / stepTwoProduct (a + 4) s) * _ = (_ / stepTwoProduct (a + 2 + 4) s) * _
  field_simp
  calc
    _ = (stepTwoProduct (a + 1) q * (a + 1 + 2 * (q : ℝ))) *
        ((a + 4) * stepTwoProduct (a + 2 + 4) s) *
        (stepTwoProduct 1 x * stepTwoProduct 1 y * stepTwoProduct 1 z) := by ring
    _ = _ := by rw [htop, ← hbottom]; ring

theorem weightedEvenMoment_lower_time (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    weightedEvenMoment a q x y z * (a + 1 + 2 * (q : ℝ)) =
      weightedEvenMoment a (q + 1) x y z *
        (a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) := by
  have hsum : q + 1 + x + y + z = q + x + y + z + 1 := by omega
  unfold weightedEvenMoment
  rw [hsum, stepTwoProduct_succ (a + 1) q, stepTwoProduct_succ (a + 4)]
  have hP : stepTwoProduct (a + 4) (q + x + y + z) ≠ 0 :=
    (stepTwoProduct_pos (by linarith) _).ne'
  have hQ : a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem weightedEvenMoment_lower_x (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    weightedEvenMoment a q x y z * (1 + 2 * (x : ℝ)) =
      weightedEvenMoment a q (x + 1) y z *
        (a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) := by
  have hsum : q + (x + 1) + y + z = q + x + y + z + 1 := by omega
  unfold weightedEvenMoment
  rw [hsum, stepTwoProduct_succ 1 x, stepTwoProduct_succ (a + 4)]
  have hP : stepTwoProduct (a + 4) (q + x + y + z) ≠ 0 :=
    (stepTwoProduct_pos (by linarith) _).ne'
  have hQ : a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem weightedEvenMoment_space_permute (a : ℝ) (q x y z : ℕ) :
    weightedEvenMoment a q x y z = weightedEvenMoment a q y z x := by
  unfold weightedEvenMoment
  rw [show q + x + y + z = q + y + z + x by omega]
  ring

theorem weightedEvenMoment_time_derivative (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    2 * (q : ℝ) * (2 * (q : ℝ) - 1) * weightedEvenMoment (a + 2) (q - 1) x y z *
        (a + 1 + 2 * (q : ℝ)) =
      2 * (q : ℝ) * (2 * (q : ℝ) - 1) * weightedEvenMoment (a + 2) q x y z *
        (a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) := by
  cases q with
  | zero => simp
  | succ q =>
    have h := weightedEvenMoment_lower_time (a + 2) (by linarith) q x y z
    simp only [Nat.succ_sub_one] at *
    push_cast
    rw [show a + 1 + 2 * ((q : ℝ) + 1) = a + 2 + 1 + 2 * (q : ℝ) by ring,
      show a + 4 + 2 * ((q : ℝ) + 1 + x + y + z) = a + 2 + 4 + 2 * ((q : ℝ) + x + y + z) by ring]
    push_cast at h
    linear_combination (2 * ((q : ℝ) + 1) * (2 * ((q : ℝ) + 1) - 1)) * h

theorem weightedEvenMoment_space_derivative (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    2 * (x : ℝ) * (2 * (x : ℝ) - 1) * weightedEvenMoment (a + 2) q (x - 1) y z =
      2 * (x : ℝ) * weightedEvenMoment (a + 2) q x y z *
        (a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) := by
  cases x with
  | zero => simp
  | succ x =>
    have h := weightedEvenMoment_lower_x (a + 2) (by linarith) q x y z
    simp only [Nat.succ_sub_one] at *
    push_cast at *
    linear_combination (2 * ((x : ℝ) + 1)) * h

theorem weightedEvenMoment_laplacian (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    let m : ℝ := 2 * ((q + x + y + z : ℕ) : ℝ)
    let M := weightedEvenMoment (a + 2) q x y z
    ((a + 2) * (a + 4)) * (weightedEvenMoment a q x y z - M) =
      2 * (q : ℝ) * (2 * (q : ℝ) - 1) * weightedEvenMoment (a + 2) (q - 1) x y z +
      2 * (x : ℝ) * (2 * (x : ℝ) - 1) * weightedEvenMoment (a + 2) q (x - 1) y z +
      2 * (y : ℝ) * (2 * (y : ℝ) - 1) * weightedEvenMoment (a + 2) q x (y - 1) z +
      2 * (z : ℝ) * (2 * (z : ℝ) - 1) * weightedEvenMoment (a + 2) q x y (z - 1) -
      m * (m + 2) * M := by
  dsimp only
  have ht := weightedEvenMoment_time_derivative a ha q x y z
  have hx := weightedEvenMoment_space_derivative a ha q x y z
  have hy := weightedEvenMoment_space_derivative a ha q y z x
  have hz := weightedEvenMoment_space_derivative a ha q z x y
  have hshift := weightedEvenMoment_shift a ha q x y z
  rw [← weightedEvenMoment_space_permute _ q x (y - 1) z,
      ← weightedEvenMoment_space_permute _ q x y z,
      show q + y + z + x = q + x + y + z by omega] at hy
  rw [weightedEvenMoment_space_permute _ q (z - 1) x y,
      weightedEvenMoment_space_permute _ q z x y,
      show q + z + x + y = q + x + y + z by omega] at hz
  rw [hx, hy, hz]
  apply (mul_right_cancel₀ (show a + 1 + 2 * (q : ℝ) ≠ 0 by positivity))
  push_cast at *
  linear_combination (a + 2) * hshift - ht

end PauliHierarchy
