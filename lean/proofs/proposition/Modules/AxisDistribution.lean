import AxisParity

open scoped BigOperators

namespace PauliHierarchy

noncomputable def realAxisSign (b : Bool) : ℝ := (signedAxis b : ℝ)

theorem axis_distribution_bound {n : ℕ} (hn : Odd n)
    (mass : (Fin n → Bool) → ℝ) (nonneg : ∀ signs, 0 ≤ mass signs)
    (normal : ∑ signs, mass signs = 1) :
    1 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ signs : Fin n → Bool,
      mass signs * (realAxisSign (signs i) * realAxisSign (signs j)) := by
  have hsq (s : Fin n → Bool) : 1 ≤ (∑ i, realAxisSign (s i)) ^ 2 := by
    have hcast : ((1 : ℤ) : ℝ) ≤ (((∑ i, signedAxis (s i)) ^ 2 : ℤ) : ℝ) :=
      Int.cast_le.mpr (signedAxis_odd_sum_sq hn s)
    simpa only [realAxisSign, Int.cast_pow, Int.cast_sum, Int.cast_one] using hcast
  calc
    1 = ∑ s, mass s * 1 := by simpa only [mul_one] using normal.symm
    _ ≤ ∑ s, mass s * (∑ i, realAxisSign (s i)) ^ 2 :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsq s) (nonneg s)
    _ = _ := by
      simp_rw [pow_two, Fintype.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

end PauliHierarchy
