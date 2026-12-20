import PolynomialMoments

open scoped BigOperators
open MvPolynomial

namespace PauliHierarchy

noncomputable def quaternionNormSq : QuaternionPolynomial :=
  ∑ i : Fin 4, (X i) ^ 2

theorem weightedEvenMoment_lower_y (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    weightedEvenMoment a q x y z * (1 + 2 * (y : ℝ)) =
      weightedEvenMoment a q x (y + 1) z *
        (a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) := by
  have h := weightedEvenMoment_lower_x a ha q y z x
  rw [← weightedEvenMoment_space_permute _ q x y z,
    ← weightedEvenMoment_space_permute _ q x (y + 1) z,
    show q + y + z + x = q + x + y + z by omega] at h
  exact h

theorem weightedEvenMoment_lower_z (a : ℝ) (ha : 0 ≤ a) (q x y z : ℕ) :
    weightedEvenMoment a q x y z * (1 + 2 * (z : ℝ)) =
      weightedEvenMoment a q x y (z + 1) *
        (a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)) := by
  have h := weightedEvenMoment_lower_x a ha q z x y
  rw [weightedEvenMoment_space_permute _ q z x y,
    weightedEvenMoment_space_permute _ q (z + 1) x y,
    show q + z + x + y = q + x + y + z by omega] at h
  exact h

theorem weightedMonomial_normSq (a : ℝ) (ha : 0 ≤ a) (e : Fin 4 →₀ ℕ) :
    (∑ i : Fin 4, weightedMonomial a (e + Finsupp.single i 2)) = weightedMonomial a e := by
  have heven (i j : Fin 4) : Even ((e + Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j) ↔ Even (e j) := by
    by_cases h : j = i
    · subst j
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
    · simp [Finsupp.single_eq_of_ne h]
  by_cases h : ∀ j, Even (e j)
  · have hf (i j : Fin 4) :
        (e + Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j / 2 =
        e j / 2 + if i = j then 1 else 0 := by
      by_cases he : i = j
      · subst j
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, ite_true]
        omega
      · simp [Finsupp.single_eq_of_ne (Ne.symm he), he]
    have hm (i : Fin 4) : ∀ j, Even ((e + Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j) :=
      fun j => (heven i j).mpr (h j)
    simp only [weightedMonomial, ite_eq_left h, ite_eq_left (hm _), hf]
    let q := e 0 / 2
    let x := e 1 / 2
    let y := e 2 / 2
    let z := e 3 / 2
    let b := a + 4 + 2 * ((q + x + y + z : ℕ) : ℝ)
    have hb : b ≠ 0 := by dsimp [b]; positivity
    apply mul_right_cancel₀ hb
    have hsum {f : Fin 4 → ℝ} : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
      simp [Fin.sum_univ_succ, add_assoc]
    rw [hsum]
    simp only [Fin.reduceEq, ite_true, ite_false, Nat.add_zero]
    change (weightedEvenMoment a (q + 1) x y z + weightedEvenMoment a q (x + 1) y z +
      weightedEvenMoment a q x (y + 1) z + weightedEvenMoment a q x y (z + 1)) * b =
      weightedEvenMoment a q x y z * b
    rw [add_mul, add_mul, add_mul]
    unfold b
    rw [← weightedEvenMoment_lower_time a ha, ← weightedEvenMoment_lower_x a ha,
      ← weightedEvenMoment_lower_y a ha, ← weightedEvenMoment_lower_z a ha]
    push_cast
    ring
  · have hh (i : Fin 4) : ¬ ∀ j, Even ((e + Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j) :=
      fun hi => h (fun j => (heven i j).mp (hi j))
    simp only [weightedMonomial, ite_eq_right h, ite_eq_right (hh _), Finset.sum_const_zero]

theorem weightedPolynomial_normSq_mul (a : ℝ) (ha : 0 ≤ a) (f : QuaternionPolynomial) :
    weightedPolynomial a (quaternionNormSq * f) = weightedPolynomial a f := by
  have hmon (e : Fin 4 →₀ ℕ) (b : ℂ) : weightedPolynomial a (quaternionNormSq * monomial e b) =
      weightedPolynomial a (monomial e b) := by
    unfold quaternionNormSq
    simp only [Finset.sum_mul, map_sum, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, weightedPolynomial_monomial]
    simp_rw [add_comm (Finsupp.single _ _), ← Finset.mul_sum, ← Complex.ofReal_sum,
      weightedMonomial_normSq a ha]
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [Finset.mul_sum, map_sum, hmon]

end PauliHierarchy
