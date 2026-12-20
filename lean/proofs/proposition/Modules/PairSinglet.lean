import MatrixMoments
import TensorPauli

open scoped Matrix ComplexConjugate Kronecker

namespace PauliHierarchy

abbrev QubitPair := Fin 2 × Fin 2

noncomputable def singlet (x : QubitPair) : ℂ :=
  if x = (0, 1) then (1 + Complex.I) / 2
  else if x = (1, 0) then -((1 + Complex.I) / 2)
  else 0

def pairLeft (a : Fin 3) : Matrix QubitPair QubitPair ℂ := fun x y =>
  localPauli a x.1 y.1 * (if x.2 = y.2 then 1 else 0)

def pairRight (a : Fin 3) : Matrix QubitPair QubitPair ℂ := fun x y =>
  (if x.1 = y.1 then 1 else 0) * localPauli a x.2 y.2

theorem singlet_normalized : vectorPairing singlet singlet = 1 := by
  unfold vectorPairing
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change (conj (singlet (0, 0)) * singlet (0, 0) + conj (singlet (0, 1)) * singlet (0, 1)) +
    (conj (singlet (1, 0)) * singlet (1, 0) + conj (singlet (1, 1)) * singlet (1, 1)) = 1
  norm_num [singlet, map_div₀, Complex.conj_I, map_ofNat]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

theorem pairPauli_singlet_zero (a : Fin 3) : (pairLeft a + pairRight a) *ᵥ singlet = 0 := by
  funext x
  rcases x with ⟨i, j⟩
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      pairLeft, pairRight, singlet, localPauli]

theorem pairLeft_eq (a : Fin 3) : pairLeft a = localPauli a ⊗ₖ (1 : QubitMatrix) := rfl

theorem pairRight_eq (a : Fin 3) : pairRight a = (1 : QubitMatrix) ⊗ₖ localPauli a := rfl

def pairGate (side : Fin 2) (a : Fin 3) : Matrix QubitPair QubitPair ℂ :=
  if side = 0 then pairLeft a else pairRight a

theorem pairGate_adjoint (side : Fin 2) (a : Fin 3) : (pairGate side a)ᴴ = pairGate side a := by
  by_cases h : side = 0 <;>
    simp [pairGate, h, pairLeft_eq, pairRight_eq, Matrix.conjTranspose_kronecker, localPauli_adjoint]

theorem pairGate_square (side : Fin 2) (a : Fin 3) : pairGate side a * pairGate side a = 1 := by
  by_cases h : side = 0 <;>
    simp [pairGate, h, pairLeft_eq, pairRight_eq, ← Matrix.mul_kronecker_mul, localPauli_square]

theorem pairGate_anticomm (side : Fin 2) {a b : Fin 3} (hne : a ≠ b) :
    pairGate side a * pairGate side b = -(pairGate side b * pairGate side a) := by
  by_cases h : side = 0 <;>
    simp [pairGate, h, pairLeft_eq, pairRight_eq, ← Matrix.mul_kronecker_mul, localPauli_anticomm hne] <;>
    ext x y : 1 <;> simp [Matrix.kroneckerMap]

theorem pairGate_commute {left right : Fin 2} (hne : left ≠ right) (a b : Fin 3) :
    pairGate left a * pairGate right b = pairGate right b * pairGate left a := by
  fin_cases left <;> fin_cases right
  all_goals
    first
    | exact False.elim (hne rfl)
    | simp [pairGate, pairLeft_eq, pairRight_eq, ← Matrix.mul_kronecker_mul]

end PauliHierarchy
