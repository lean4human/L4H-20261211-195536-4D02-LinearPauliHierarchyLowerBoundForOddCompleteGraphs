import TensorPauli
import MatrixMoments

open scoped BigOperators Matrix

namespace PauliHierarchy

-- The local digit and phase convention follows Uniform.PauliSystems in the
-- accepted 8912 proof, adapted here to an arbitrary number of sites.
-- https://github.com/lean4human/L4H-20261212-024253-8912-UniformCertificationRemovesStabilizerPromise/blob/45a6a16480f89e479f860ac92ae7acacf30c9d99/lean/proofs/proposition/Modules/PauliSystems.lean
-- Attribution: ElonSG, CC BY 4.0.

def digitPauli (a : Fin 4) : QubitMatrix :=
  ![1, localPauli 0, localPauli 1, localPauli 2] a

def digitProduct (a b : Fin 4) : Fin 4 := Fin.ofNat 4 (a.val ^^^ b.val)

def digitPhase (a b : Fin 4) : ℕ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0 else if a.val % 3 + 1 = b.val then 1 else 3

theorem digitPauli_zero : digitPauli 0 = 1 := rfl

theorem digitPauli_succ (a : Fin 3) : digitPauli a.succ = localPauli a := by
  fin_cases a <;> rfl

theorem digitPauli_mul (a b : Fin 4) : digitPauli a * digitPauli b =
    Complex.I ^ digitPhase a b • digitPauli (digitProduct a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [digitPauli, localPauli, digitPhase, digitProduct, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.ofNat, Complex.I_sq, pow_succ, Complex.I_mul_I]

abbrev PauliString (n : ℕ) := Fin n → Fin 4

def pauliStringMatrix {n : ℕ} (p : PauliString n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  slotProduct fun i => digitPauli (p i)

def letterString {n : ℕ} (a : Letter n) : PauliString n :=
  fun i => if i = a.1 then a.2.succ else 0

theorem pauliStringMatrix_letter {n : ℕ} (a : Letter n) :
    pauliStringMatrix (letterString a) = pauliGate a := by
  unfold pauliStringMatrix pauliGate
  congr 1
  funext i
  by_cases hi : i = a.1 <;> simp [letterString, pauliSlots, hi, digitPauli_succ, digitPauli_zero]

theorem pauliStringMatrix_mul {n : ℕ} (p q : PauliString n) :
    pauliStringMatrix p * pauliStringMatrix q =
      Complex.I ^ (∑ i, digitPhase (p i) (q i)) •
        pauliStringMatrix (fun i => digitProduct (p i) (q i)) := by
  simp only [pauliStringMatrix, slotProduct_mul, digitPauli_mul]
  ext x y : 1
  simp only [slotProduct, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

def stringSupport {n : ℕ} (p : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≠ 0

theorem digitProduct_zero (a : Fin 4) : digitProduct a 0 = a := by fin_cases a <;> decide

theorem digitProduct_left_zero (a : Fin 4) : digitProduct 0 a = a := by fin_cases a <;> decide

theorem stringSupport_letter_mul {n : ℕ} (p : PauliString n) (a : Letter n) :
    (stringSupport (fun i => digitProduct (letterString a i) (p i))).card ≤
      (stringSupport p).card + 1 := by
  have hsub : stringSupport (fun i => digitProduct (letterString a i) (p i)) ⊆
      insert a.1 (stringSupport p) := by
    intro i hi
    by_cases h : i = a.1
    · simp [h]
    · simp only [stringSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [stringSupport, h, letterString, digitProduct_left_zero] at hi ⊢
      exact hi
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

def reducePauliWord {n : ℕ} : Word n → ℕ × PauliString n
  | [] => (0, fun _ => 0)
  | a :: w =>
    let prior := reducePauliWord w
    (prior.1 + ∑ i, digitPhase (letterString a i) (prior.2 i),
      fun i => digitProduct (letterString a i) (prior.2 i))

theorem reduced_word_matrix {n : ℕ} (w : Word n) :
    matrixWord pauliGate w = Complex.I ^ (reducePauliWord w).1 • pauliStringMatrix (reducePauliWord w).2 := by
  induction w with
  | nil => simp [matrixWord, reducePauliWord, pauliStringMatrix, digitPauli_zero, slotProduct_one]
  | cons a w ih =>
    change pauliGate a * matrixWord pauliGate w = _
    rw [ih, Matrix.mul_smul, ← pauliStringMatrix_letter, pauliStringMatrix_mul]
    simp [reducePauliWord, pow_add, smul_smul]

theorem reduced_word_support {n : ℕ} (w : Word n) :
    (stringSupport (reducePauliWord w).2).card ≤ w.length := by
  induction w with
  | nil => simp [reducePauliWord, stringSupport]
  | cons a w ih =>
    exact (stringSupport_letter_mul (reducePauliWord w).2 a).trans (Nat.succ_le_succ ih)

end PauliHierarchy
