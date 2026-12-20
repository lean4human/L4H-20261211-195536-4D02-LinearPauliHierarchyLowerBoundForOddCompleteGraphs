import PolynomialMoments

open scoped BigOperators
open MvPolynomial

namespace PauliHierarchy

theorem pderiv_finset_prod {I : Type*} [DecidableEq I] (c : Fin 4) (s : Finset I)
    (p : I → QuaternionPolynomial) :
    pderiv c (∏ i ∈ s, p i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, p j) * pderiv c (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, (pderiv c).leibniz, smul_eq_mul, smul_eq_mul, ih, Finset.sum_insert hi,
      Finset.erase_insert hi, Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (fun hm => hi (Finset.erase_subset _ _ hm)), mul_assoc]

theorem pderiv_const_times_prod {I : Type*} [DecidableEq I]
    (c : Fin 4) (s : Finset I) (p : I → QuaternionPolynomial) (u : ℂ) :
    pderiv c ((∏ i ∈ s, p i) * C u) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, p j) * pderiv c (p i) * C u := by
  rw [(pderiv c).leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul, pderiv_finset_prod, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pderiv_finset_prod_twice {I : Type*} [DecidableEq I] (c : Fin 4) (s : Finset I)
    (p : I → QuaternionPolynomial) (u : I → ℂ) (hu : ∀ i, pderiv c (p i) = C (u i)) :
    pderiv c (pderiv c (∏ i ∈ s, p i)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i,
        (∏ l ∈ (s.erase i).erase j, p l) * C (u j * u i) := by
  rw [pderiv_finset_prod c s]
  simp_rw [hu, map_sum, pderiv_const_times_prod, hu, mul_assoc, map_mul]

end PauliHierarchy
