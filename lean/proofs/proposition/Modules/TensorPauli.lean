import PauliModel

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def localPauli (a : Fin 3) : QubitMatrix :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] a

theorem localPauli_adjoint (a : Fin 3) : (localPauli a)ᴴ = localPauli a := by
  fin_cases a <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;> simp [localPauli]

theorem localPauli_square (a : Fin 3) : localPauli a * localPauli a = 1 := by
  fin_cases a <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [localPauli, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem localPauli_anticomm {a b : Fin 3} (hne : a ≠ b) :
    localPauli a * localPauli b = -(localPauli b * localPauli a) := by
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact False.elim (hne rfl)
    | ext i j : 1; fin_cases i <;> fin_cases j <;>
        norm_num [localPauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

def slotProduct {ι Q : Type*} [Fintype ι] (A : ι → Matrix Q Q ℂ) :
    Matrix (ι → Q) (ι → Q) ℂ := fun x y => ∏ i, A i (x i) (y i)

theorem slotProduct_mul {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]
    (A B : ι → Matrix Q Q ℂ) :
    slotProduct A * slotProduct B = slotProduct (fun i => A i * B i) := by
  ext x y : 1
  simp only [Matrix.mul_apply, slotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

theorem slotProduct_adjoint {ι Q : Type*} [Fintype ι] (A : ι → Matrix Q Q ℂ) :
    (slotProduct A)ᴴ = slotProduct (fun i => (A i)ᴴ) := by
  ext x y : 1
  simp [slotProduct, star_prod]

theorem slotProduct_one {ι Q : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Q] :
    slotProduct (fun _ : ι => (1 : Matrix Q Q ℂ)) = 1 := by
  classical
  ext x y : 1
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp [slotProduct]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem slotProduct_neg_slot {ι Q : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix Q Q ℂ) (j : ι) :
    slotProduct (fun i => if i = j then -A i else A i) = -(slotProduct A) := by
  ext x y : 1
  simp only [slotProduct, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => A i (x i) (y i)) (Finset.mem_univ j)]
  simp only [ite_true, Matrix.neg_apply, neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_erase.mp hi).1]

noncomputable def slotVector {ι Q : Type*} [Fintype ι] (v : ι → Q → ℂ) (x : ι → Q) : ℂ :=
  ∏ i, v i (x i)

theorem slotProduct_mulVec {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]
    (A : ι → Matrix Q Q ℂ) (v : ι → Q → ℂ) :
    slotProduct A *ᵥ slotVector v = slotVector (fun i => A i *ᵥ v i) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, slotProduct, slotVector, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => A i (x i) y * v i y)).symm

def pauliSlots {n : ℕ} (a : Letter n) (i : Fin n) : QubitMatrix :=
  if i = a.1 then localPauli a.2 else 1

def pauliGate {n : ℕ} (a : Letter n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  slotProduct (pauliSlots a)

theorem pauliGate_adjoint {n : ℕ} (a : Letter n) : (pauliGate a)ᴴ = pauliGate a := by
  rw [pauliGate, slotProduct_adjoint]
  congr 1
  funext i
  by_cases h : i = a.1 <;> simp [pauliSlots, h, localPauli_adjoint]

theorem pauliGate_square {n : ℕ} (a : Letter n) : pauliGate a * pauliGate a = 1 := by
  simp only [pauliGate, slotProduct_mul, ← slotProduct_one (ι := Fin n) (Q := Fin 2)]
  congr 1
  funext i
  by_cases h : i = a.1 <;> simp [pauliSlots, h, localPauli_square]

theorem pauliGate_anticomm {n : ℕ} (i : Fin n) (a b : Fin 3) (hne : a ≠ b) :
    pauliGate (i, a) * pauliGate (i, b) = -(pauliGate (i, b) * pauliGate (i, a)) := by
  simp only [pauliGate, slotProduct_mul, ← slotProduct_neg_slot _ i]
  congr 1
  funext j
  by_cases h : j = i <;> simp [pauliSlots, h, localPauli_anticomm hne]

theorem pauliGate_commute {n : ℕ} (i j : Fin n) (a b : Fin 3) (hne : i ≠ j) :
    pauliGate (i, a) * pauliGate (j, b) = pauliGate (j, b) * pauliGate (i, a) := by
  simp only [pauliGate, slotProduct_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · simp [pauliSlots, hi, hne]
  · by_cases hj : k = j <;> simp [pauliSlots, hi, hj, hne.symm]

end PauliHierarchy
