import WeightedMoments

open scoped BigOperators
open MvPolynomial

namespace PauliHierarchy

abbrev QuaternionPolynomial := MvPolynomial (Fin 4) ℂ

noncomputable def weightedMonomial (a : ℝ) (e : Fin 4 →₀ ℕ) : ℝ :=
  if ∀ i, Even (e i) then weightedEvenMoment a (e 0 / 2) (e 1 / 2) (e 2 / 2) (e 3 / 2) else 0

noncomputable def weightedPolynomial (a : ℝ) : QuaternionPolynomial →ₗ[ℂ] ℂ :=
  (Finsupp.lsum ℂ (fun e : Fin 4 →₀ ℕ =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (weightedMonomial a e : ℂ))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem weightedPolynomial_monomial (a : ℝ) (e : Fin 4 →₀ ℕ) (b : ℂ) :
    weightedPolynomial a (monomial e b) = b * (weightedMonomial a e : ℂ) := by
  unfold weightedPolynomial
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  change Finsupp.lsum ℂ (fun e : Fin 4 →₀ ℕ =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (weightedMonomial a e : ℂ)) (Finsupp.single e b) = _
  rw [Finsupp.lsum_single]
  rfl

noncomputable def polynomialLaplacian : QuaternionPolynomial →ₗ[ℂ] QuaternionPolynomial :=
  ∑ i : Fin 4, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

theorem polynomialLaplacian_monomial (e : Fin 4 →₀ ℕ) (b : ℂ) :
    polynomialLaplacian (monomial e b) =
      ∑ i : Fin 4, monomial (e - Finsupp.single i (2 : ℕ))
        (b * (e i : ℂ) * ((e i - 1 : ℕ) : ℂ)) := by
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  change pderiv i (pderiv i (monomial e b)) = _
  rw [pderiv_monomial, pderiv_monomial, Finsupp.tsub_apply, Finsupp.single_eq_same]
  have he : e - Finsupp.single i (1 : ℕ) - Finsupp.single i 1 = e - Finsupp.single i 2 := by
    ext j
    by_cases hij : j = i
    · subst j
      simp [Finsupp.tsub_apply]
      omega
    · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij]
  rw [he]

theorem weightedMonomial_derivative_at_even {a : ℝ} {e : Fin 4 →₀ ℕ}
    (he : ∀ i, Even (e i)) (i : Fin 4) :
    ((e i : ℝ) * ((e i - 1 : ℕ) : ℝ)) * weightedMonomial a (e - Finsupp.single i (2 : ℕ)) =
      (2 * ((e i / 2 : ℕ) : ℝ) * (2 * ((e i / 2 : ℕ) : ℝ) - 1)) *
        weightedEvenMoment a
          (e 0 / 2 - if i = 0 then 1 else 0) (e 1 / 2 - if i = 1 then 1 else 0)
          (e 2 / 2 - if i = 2 then 1 else 0) (e 3 / 2 - if i = 3 then 1 else 0) := by
  have heq (j : Fin 4) : e j = 2 * (e j / 2) := by
    obtain ⟨k, hk⟩ := he j
    omega
  have hsub (j : Fin 4) :
      (e - Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j = 2 * (e j / 2 - if i = j then 1 else 0) := by
    by_cases h : i = j
    · subst j
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, ite_true]
      have := heq i; omega
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm h), tsub_zero, h, ite_false]
      exact heq j
  have hall : ∀ j, Even ((e - Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j) := by
    intro j
    refine ⟨e j / 2 - if i = j then 1 else 0, ?_⟩
    have := hsub j
    omega
  have hhalf (j : Fin 4) :
      (e - Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j / 2 = e j / 2 - if i = j then 1 else 0 := by have := hsub j; omega
  simp only [weightedMonomial, ite_eq_left hall, hhalf]
  by_cases hz : e i = 0
  · simp [hz]
  · rw [Nat.cast_sub (by omega : 1 ≤ e i)]
    have hi : (e i : ℝ) = 2 * ((e i / 2 : ℕ) : ℝ) := by exact_mod_cast heq i
    rw [hi, Nat.cast_one]

theorem weightedMonomial_derivative_at_odd {a : ℝ} {e : Fin 4 →₀ ℕ}
    (he : ¬ ∀ i, Even (e i)) (i : Fin 4) :
    ((e i : ℝ) * ((e i - 1 : ℕ) : ℝ)) * weightedMonomial a (e - Finsupp.single i (2 : ℕ)) = 0 := by
  by_cases hsmall : e i < 2
  · have hlast : e i - 1 = 0 := by omega
    simp [hlast]
  · have hnot : ¬ ∀ j, Even ((e - Finsupp.single i (2 : ℕ) : Fin 4 →₀ ℕ) j) := by
      intro hall
      apply he
      intro j
      have hj := hall j
      by_cases h : j = i
      · subst j
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj
        obtain ⟨k, hk⟩ := hj
        refine ⟨k + 1, ?_⟩
        omega
      · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h] using hj
    simp only [weightedMonomial, ite_eq_right hnot, mul_zero]

theorem weightedPolynomial_monomial_laplacian (a : ℝ) (ha : 0 ≤ a)
    (e : Fin 4 →₀ ℕ) (b : ℂ) (m : ℕ) (hm : e.degree = m) :
    ((((a + 2) * (a + 4) : ℝ) : ℂ)) *
        (weightedPolynomial a (monomial e b) - weightedPolynomial (a + 2) (monomial e b)) =
      weightedPolynomial (a + 2) (polynomialLaplacian (monomial e b)) -
      ((m : ℂ) * ((m : ℂ) + 2)) * weightedPolynomial (a + 2) (monomial e b) := by
  simp only [polynomialLaplacian_monomial, map_sum, weightedPolynomial_monomial]
  let H (i : Fin 4) := ((e i : ℝ) * ((e i - 1 : ℕ) : ℝ)) *
    weightedMonomial (a + 2) (e - Finsupp.single i (2 : ℕ))
  have hreshuffle : (∑ i : Fin 4, b * (e i : ℂ) * ((e i - 1 : ℕ) : ℂ) *
      (weightedMonomial (a + 2) (e - Finsupp.single i (2 : ℕ)) : ℂ)) =
      b * (∑ i : Fin 4, H i : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast [H]
    ring
  rw [hreshuffle]
  have hreal :
      ((a + 2) * (a + 4)) * (weightedMonomial a e - weightedMonomial (a + 2) e) =
        (∑ i : Fin 4, H i) - ((m : ℝ) * ((m : ℝ) + 2)) * weightedMonomial (a + 2) e := by
    by_cases he : ∀ j, Even (e j)
    · have hdegree : e.degree = e 0 + e 1 + e 2 + e 3 := by
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp)]
        norm_num [Fin.sum_univ_succ, add_assoc]
      have hdouble (i : Fin 4) : e i = 2 * (e i / 2) := by
        obtain ⟨j, hj⟩ := he i
        omega
      have hM : m = 2 * (e 0 / 2 + e 1 / 2 + e 2 / 2 + e 3 / 2) := by
        have h0 := hdouble 0
        have h1 := hdouble 1
        have h2 := hdouble 2
        have h3 := hdouble 3
        omega
      have h0 := weightedMonomial_derivative_at_even (a := a + 2) he 0
      have h1 := weightedMonomial_derivative_at_even (a := a + 2) he 1
      have h2 := weightedMonomial_derivative_at_even (a := a + 2) he 2
      have h3 := weightedMonomial_derivative_at_even (a := a + 2) he 3
      change H 0 = _ at h0
      change H 1 = _ at h1
      change H 2 = _ at h2
      change H 3 = _ at h3
      rw [show (∑ i : Fin 4, H i) = H 0 + (H 1 + (H 2 + H 3)) by
        simp [Fin.sum_univ_succ]]
      rw [h0, h1, h2, h3]
      simpa [weightedMonomial, he, hM, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using
        weightedEvenMoment_laplacian a ha (e 0 / 2) (e 1 / 2) (e 2 / 2) (e 3 / 2)
    · have hz : ∀ i, H i = 0 := fun i => weightedMonomial_derivative_at_odd he i
      simp only [weightedMonomial, ite_eq_right he, hz, Finset.sum_const_zero, sub_zero, mul_zero]
  have hcomplex := congrArg (fun x : ℝ => (x : ℂ)) hreal
  push_cast at hcomplex ⊢
  linear_combination b * hcomplex

theorem weightedPolynomial_laplacian (a : ℝ) (ha : 0 ≤ a)
    (f : QuaternionPolynomial) (m : ℕ) (hm : f.IsHomogeneous m) :
    ((((a + 2) * (a + 4) : ℝ) : ℂ)) *
        (weightedPolynomial a f - weightedPolynomial (a + 2) f) =
      weightedPolynomial (a + 2) (polynomialLaplacian f) -
      ((m : ℂ) * ((m : ℂ) + 2)) * weightedPolynomial (a + 2) f := by
  let T : QuaternionPolynomial →ₗ[ℂ] ℂ :=
    ((((a + 2) * (a + 4) : ℝ) : ℂ)) • (weightedPolynomial a - weightedPolynomial (a + 2))
  let U : QuaternionPolynomial →ₗ[ℂ] ℂ :=
    (weightedPolynomial (a + 2)).comp polynomialLaplacian -
      ((m : ℂ) * ((m : ℂ) + 2)) • weightedPolynomial (a + 2)
  change T f = U f
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact weightedPolynomial_monomial_laplacian a ha e _ m
    ((Finsupp.degree_apply e).trans (hm.degree_eq_sum_deg_support he).symm)

end PauliHierarchy
