import WeightedTensorStep

open scoped BigOperators Matrix Topology
open Filter MvPolynomial

namespace PauliHierarchy

noncomputable def tensorExponent {I : Type*} [Fintype I] (label : I → Fin 4) : Fin 4 →₀ ℕ :=
  ∑ i, Finsupp.single (label i) 1

theorem tensorExponent_apply {I : Type*} [Fintype I] (label : I → Fin 4) (j : Fin 4) :
    tensorExponent label j = (Finset.univ.filter fun i => label i = j).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [tensorExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem weightedTensor_expansion {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) (x y : I → Fin 2) :
    weightedTensor a x y = ∑ label : I → Fin 4,
      (∏ i, quaternionCoefficient (label i) (x i) (y i)) *
        (weightedMonomial a (tensorExponent label) : ℂ) := by
  unfold weightedTensor quaternionTensor quaternionMatrix
  rw [Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro label _
  simp only [C_mul_X_eq_monomial, ← monomial_sum_prod, weightedPolynomial_monomial,
    tensorExponent]

theorem quaternionCoefficient_star {j : Fin 4} (x y : Fin 2) :
    star (quaternionCoefficient j y x) =
      (if j = 0 then (1 : ℂ) else -1) * quaternionCoefficient j x y := by
  by_cases hj : j = 0
  · subst j
    simp [quaternionCoefficient, Matrix.one_apply, eq_comm]
  · have hs := congrFun (congrFun (localPauli_adjoint (j.pred hj)) x) y
    change star (localPauli (j.pred hj) y x) = _ at hs
    simp [quaternionCoefficient, hj, Complex.conj_I, hs, smul_eq_mul]

theorem weightedTensor_hermitian {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) :
    (weightedTensor (I := I) a).IsHermitian := by
  classical
  change (weightedTensor (I := I) a)ᴴ = weightedTensor a
  ext x y : 1
  simp only [Matrix.conjTranspose_apply, weightedTensor_expansion, star_sum, star_mul,
    star_prod]
  apply Finset.sum_congr rfl
  intro label _
  by_cases he : ∀ j, Even (tensorExponent label j)
  · simp_rw [quaternionCoefficient_star, Finset.prod_mul_distrib]
    have hf : (∏ i : I, if label i = 0 then (1 : ℂ) else -1) = 1 := by
      let f (j : Fin 4) : ℂ := if j = 0 then 1 else -1
      change (∏ i : I, f (label i)) = 1
      rw [← Finset.prod_fiberwise' Finset.univ label f]
      apply Finset.prod_eq_one
      intro j _
      rw [Finset.prod_const]
      by_cases hj : j = 0
      · simp [f, hj]
      · have hjEven := he j
        rw [tensorExponent_apply] at hjEven
        simpa [f, hj] using hjEven.neg_one_pow (α := ℂ)
    rw [hf, one_mul]
    next => simp [Complex.conj_ofReal, mul_comm]
  · simp [weightedMonomial, he]

end PauliHierarchy
