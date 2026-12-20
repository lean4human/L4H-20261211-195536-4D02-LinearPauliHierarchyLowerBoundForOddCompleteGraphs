import CoefficientProjection

open scoped BigOperators Matrix

namespace PauliHierarchy

theorem coefficient_matrix_projection {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (x : I → ℂ) :
    ∃ y : I → ℂ, ∃ c : J → ℂ, x = y + M *ᵥ c ∧ Mᴴ *ᵥ y = 0 := by
  classical
  obtain ⟨y, c, hsum, hker⟩ :=
    coefficient_projection M.toEuclideanLin (WithLp.toLp 2 x)
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hker
  exact ⟨y.ofLp, c.ofLp, congrArg WithLp.ofLp hsum, congrArg WithLp.ofLp hker⟩

noncomputable def incidenceColumns {I J V : Type*} [DecidableEq I] [Fintype V]
    (sites : J → Finset V) (insertAt : J → V → I) : Matrix I J ℂ :=
  fun p j => ∑ i ∈ sites j, if p = insertAt j i then 1 else 0

theorem incidenceColumns_adjoint_apply {I J V : Type*} [DecidableEq I] [Fintype I] [Fintype V]
    (sites : J → Finset V) (insertAt : J → V → I) (y : I → ℂ) (j : J) :
    ((incidenceColumns sites insertAt)ᴴ *ᵥ y) j = ∑ i ∈ sites j, y (insertAt j i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, incidenceColumns,
    star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [apply_ite star, Pi.single_apply, ite_mul]

theorem incidence_projection {I J V : Type*} [DecidableEq I] [Fintype I] [Fintype J] [Fintype V]
    (sites : J → Finset V) (insertAt : J → V → I) (x : I → ℂ) :
    ∃ y : I → ℂ, ∃ c : J → ℂ,
      x = y + incidenceColumns sites insertAt *ᵥ c ∧
      ∀ j, ∑ i ∈ sites j, y (insertAt j i) = 0 := by
  obtain ⟨y, c, hsum, hz⟩ := coefficient_matrix_projection (incidenceColumns sites insertAt) x
  refine ⟨y, c, hsum, fun j => ?_⟩
  rw [← incidenceColumns_adjoint_apply sites insertAt y j, hz]
  rfl

theorem sum_incidenceColumns_mulVec {I J V A : Type*}
    [DecidableEq I] [Fintype I] [Fintype J] [Fintype V] [AddCommMonoid A] [Module ℂ A]
    (sites : J → Finset V) (insertAt : J → V → I) (c : J → ℂ) (f : I → A) :
    (∑ p, ((incidenceColumns sites insertAt) *ᵥ c) p • f p) =
      ∑ j, c j • ∑ i ∈ sites j, f (insertAt j i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, incidenceColumns,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul, ite_smul]

end PauliHierarchy
