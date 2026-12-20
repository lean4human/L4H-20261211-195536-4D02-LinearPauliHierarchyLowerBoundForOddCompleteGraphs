import Mathlib

open scoped BigOperators

namespace PauliHierarchy

def updateSwap {I V : Type*} [DecidableEq I] (i : I) : ((I → V) × V) ≃ ((I → V) × V) where
  toFun xv := (Function.update xv.1 i xv.2, xv.1 i)
  invFun xv := (Function.update xv.1 i xv.2, xv.1 i)
  left_inv xv := by
    rcases xv with ⟨x, v⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Function.update_of_ne h]
    · simp
  right_inv xv := by
    rcases xv with ⟨x, v⟩
    apply Prod.ext
    · funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [Function.update_of_ne h]
    · simp

theorem unrestricted_coordinate_zero {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [Nonempty V] (i : I) (f q : (I → V) → ℂ)
    (harmonic : ∀ x, ∑ v : V, f (Function.update x i v) = 0)
    (fixed : ∀ x v, q (Function.update x i v) = q x) :
    (∑ x : I → V, q x * f x) = 0 := by
  have he := (updateSwap (V := V) i).sum_comp (fun xv => q xv.1 * f xv.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ x : I → V, ∑ v : V, q (Function.update x i v) * f (Function.update x i v)) =
    ∑ x : I → V, ∑ _ : V, q x * f x at he
  have hz (x : I → V) : (∑ v : V, q (Function.update x i v) * f (Function.update x i v)) = 0 := by
    simp_rw [fixed]
    rw [← Finset.mul_sum, harmonic, mul_zero]
  simp only [hz, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  rw [← Finset.mul_sum] at he
  have hn : ((Fintype.card V : ℂ)) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  exact (mul_eq_zero.mp he.symm).resolve_left hn

theorem coordinate_complement {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [Nonempty V] [DecidableEq V] (i : I) (f q : (I → V) → ℂ) (inside : Finset V)
    (harmonic : ∀ x, ∑ v : V, f (Function.update x i v) = 0)
    (fixed : ∀ x v, q (Function.update x i v) = q x) :
    (∑ x : I → V, if x i ∈ inside then 0 else q x * f x) =
      -(∑ x : I → V, if x i ∈ inside then q x * f x else 0) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Finset.sum_add_distrib]
  have ht (x : I → V) : (if x i ∈ inside then 0 else q x * f x) +
      (if x i ∈ inside then q x * f x else 0) = q x * f x := by split <;> simp [*]
  simp only [ht]
  exact unrestricted_coordinate_zero i f q harmonic fixed

end PauliHierarchy
