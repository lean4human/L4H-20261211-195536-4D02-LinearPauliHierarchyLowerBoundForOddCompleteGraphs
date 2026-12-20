import QuaternionTensor

open scoped BigOperators Matrix
open MvPolynomial

namespace PauliHierarchy

theorem quaternionTensor_split_pair {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Fin 2) (i j : I) (hne : i ≠ j) :
    quaternionTensor x y = quaternionMatrix (x i) (y i) * quaternionMatrix (x j) (y j) *
      ∏ l ∈ (Finset.univ.erase i).erase j, quaternionMatrix (x l) (y l) := by
  unfold quaternionTensor
  let p (l : I) := quaternionMatrix (x l) (y l)
  change (∏ l, p l) = _
  have hj : j ∈ (Finset.univ : Finset I).erase i := by simp [hne.symm]
  rw [← Finset.mul_prod_erase _ p (Finset.mem_univ i), ← Finset.mul_prod_erase _ p hj, mul_assoc]

theorem quaternionTensor_sub_flip {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Fin 2) (i j : I) (hne : i ≠ j) :
    quaternionTensor x y - quaternionTensor (x ∘ Equiv.swap i j) y =
      quaternionNormSq * ((∏ l ∈ (Finset.univ.erase i).erase j, quaternionMatrix (x l) (y l)) *
        C ((1 : QubitMatrix) (x i) (y i) * (1 : QubitMatrix) (x j) (y j) -
          (1 : QubitMatrix) (x j) (y i) * (1 : QubitMatrix) (x i) (y j))) := by
  have hprod :
      (∏ l ∈ (Finset.univ.erase i).erase j, quaternionMatrix ((x ∘ Equiv.swap i j) l) (y l)) =
      ∏ l ∈ (Finset.univ.erase i).erase j, quaternionMatrix (x l) (y l) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hj := (Finset.mem_erase.mp hl).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [quaternionTensor_split_pair x y i j hne, quaternionTensor_split_pair (x ∘ Equiv.swap i j) y i j hne, hprod]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← sub_mul, quaternion_pair_antisymmetry]
  ring

theorem weightedTensor_laplacian_apply {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (ha : 0 ≤ a) (x y : I → Fin 2) :
    weightedPolynomial a (polynomialLaplacian (quaternionTensor x y)) =
      ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        (2 : ℂ) * (weightedTensor a x y - weightedTensor a (x ∘ Equiv.swap i j) y) := by
  let p (l : I) := quaternionMatrix (x l) (y l)
  let coefficient (c : Fin 4) (i : I) := quaternionCoefficient c (x i) (y i)
  have hLap : polynomialLaplacian (quaternionTensor x y) =
      ∑ c : Fin 4, ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        (∏ l ∈ (Finset.univ.erase i).erase j, p l) * C (coefficient c j * coefficient c i) := by
    simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro c _
    exact pderiv_finset_prod_twice c Finset.univ p (coefficient c)
      (fun i => quaternionMatrix_pderiv c (x i) (y i))
  rw [hLap, Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hcoeff :
      (∑ c : Fin 4, coefficient c j * coefficient c i) =
        2 * ((1 : QubitMatrix) (x i) (y i) * (1 : QubitMatrix) (x j) (y j) -
          (1 : QubitMatrix) (x j) (y i) * (1 : QubitMatrix) (x i) (y j)) := by
    simp_rw [mul_comm (coefficient _ j)]
    exact quaternion_pair_derivative (x i) (y i) (x j) (y j)
  rw [← Finset.mul_sum]
  have hs : (∑ c : Fin 4, C (coefficient c j * coefficient c i)) =
      C (∑ c : Fin 4, coefficient c j * coefficient c i) := (map_sum (C : ℂ →+* QuaternionPolynomial) _ _).symm
  rw [hs, hcoeff, map_mul C]
  simp only [weightedTensor, ← map_sub]
  rw [quaternionTensor_sub_flip x y i j hne, weightedPolynomial_normSq_mul a ha]
  let Q := (∏ l ∈ (Finset.univ.erase i).erase j, p l)
  let D : QuaternionPolynomial := C ((1 : QubitMatrix) (x i) (y i) * (1 : QubitMatrix) (x j) (y j) -
    (1 : QubitMatrix) (x j) (y i) * (1 : QubitMatrix) (x i) (y j))
  change weightedPolynomial a (Q * (C 2 * D)) = _
  rw [← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul]

end PauliHierarchy
