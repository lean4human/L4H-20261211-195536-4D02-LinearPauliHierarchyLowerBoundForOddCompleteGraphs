import PauliTrace
import MatrixFunctionalMoments

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

theorem slotProduct_trace {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]
    (A : ι → Matrix Q Q ℂ) : (slotProduct A).trace = ∏ i, (A i).trace := by
  exact (Fintype.prod_sum (fun i q => A i q q)).symm

theorem slotProduct_trace_two_sites {n : ℕ} (U : QubitMatrix) {i j : Fin n} (hne : i ≠ j)
    (a b : Fin 3) :
    (slotProduct (fun _ : Fin n => U) * pauliGate (i, a) * pauliGate (j, b)).trace =
      (U * localPauli a).trace * (U * localPauli b).trace * U.trace ^ (n - 2) := by
  classical
  simp only [pauliGate, slotProduct_mul, slotProduct_trace]
  let f (k : Fin n) := (U * pauliSlots (i, a) k * pauliSlots (j, b) k).trace
  change (∏ k : Fin n, f k) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hne.symm]
  rw [← Finset.mul_prod_erase _ f hj]
  have hfirst : f i = (U * localPauli a).trace := by simp [f, pauliSlots, hne]
  have hsecond : f j = (U * localPauli b).trace := by simp [f, pauliSlots, hne.symm]
  have hrest : (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i |>.erase j, f k) =
      U.trace ^ (n - 2) := by
    rw [show (n - 2) = ((Finset.univ : Finset (Fin n)).erase i |>.erase j).card by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
      omega]
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro k hk
    have hk₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk₂ := (Finset.mem_erase.mp hk).1
    simp [f, pauliSlots, hk₁, hk₂]
  rw [hfirst, hsecond, hrest, mul_assoc]

noncomputable def densityFunctional {V : Type*} [Fintype V]
    (K : Matrix V V ℂ) : Matrix V V ℂ →ₗ[ℂ] ℂ where
  toFun A := (K * A).trace
  map_add' A B := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.trace_smul]

theorem densityFunctional_star {V : Type*} [Fintype V] (K : Matrix V V ℂ) (hK : Kᴴ = K)
    (A : Matrix V V ℂ) : densityFunctional K Aᴴ = star (densityFunctional K A) := by
  change (K * Aᴴ).trace = star ((K * A).trace)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hK, Matrix.trace_mul_comm]

end PauliHierarchy
