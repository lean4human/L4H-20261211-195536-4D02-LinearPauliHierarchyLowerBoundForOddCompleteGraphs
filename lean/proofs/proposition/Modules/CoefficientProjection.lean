import Mathlib

open scoped BigOperators InnerProductSpace

namespace PauliHierarchy

theorem coefficient_projection {I J : Type*} [Fintype I] [Fintype J]
    (T : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I) (x : EuclideanSpace ℂ I) :
    ∃ y : EuclideanSpace ℂ I, ∃ c : EuclideanSpace ℂ J,
      x = y + T c ∧ T.adjoint y = 0 := by
  obtain ⟨r, hr, y, hy, heq⟩ := T.range.exists_add_mem_mem_orthogonal x
  obtain ⟨c, rfl⟩ := hr
  rw [T.orthogonal_range, LinearMap.mem_ker] at hy
  exact ⟨y, c, heq.trans (add_comm _ _), hy⟩

theorem coefficient_projection_pairing {I J : Type*} [Fintype I] [Fintype J]
    (T : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I) (x : EuclideanSpace ℂ I)
    (B : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I →ₗ[ℂ] ℂ)
    (left_null : ∀ c v, B (T c) v = 0)
    (right_null : ∀ v c, B v (T c) = 0) :
    ∃ y : EuclideanSpace ℂ I, T.adjoint y = 0 ∧ B x x = B y y := by
  obtain ⟨y, c, rfl, hy⟩ := coefficient_projection T x
  refine ⟨y, hy, ?_⟩
  simp [map_add, left_null, right_null]

end PauliHierarchy
