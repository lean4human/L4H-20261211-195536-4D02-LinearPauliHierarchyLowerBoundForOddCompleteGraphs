import PauliDigitCounts
import SpinCountCancellation

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

theorem pairingWeight_countWeight {n : ℕ} (p : PauliString n) :
    pairingWeight p = countWeight n (countPauliAxis p 0) (countPauliAxis p 1) (countPauliAxis p 2) := by
  have hparity : (∀ a : Fin 3, Even (countPauliAxis p a)) ↔
      countPauliAxis p 0 % 2 = 0 ∧ countPauliAxis p 1 % 2 = 0 ∧ countPauliAxis p 2 % 2 = 0 := by
    constructor
    · intro h
      exact ⟨Nat.even_iff.mp (h 0), Nat.even_iff.mp (h 1), Nat.even_iff.mp (h 2)⟩
    · intro h a
      fin_cases a
      · exact Nat.even_iff.mpr h.1
      · exact Nat.even_iff.mpr h.2.1
      · exact Nat.even_iff.mpr h.2.2
  simp only [pairingWeight, countWeight, hparity]

theorem pairingWeight_rotated {n : ℕ} (p : PauliString n) (a : Fin 3) :
    pairingWeight p = countWeight n (countPauliAxis p a) (countPauliAxis p (a + 1))
      (countPauliAxis p (a + 2)) := by
  rw [pairingWeight_countWeight]
  fin_cases a
  · rfl
  · exact (countWeight_symm_first _ _ _ _).trans (countWeight_symm_last _ _ _ _)
  · exact (countWeight_symm_last _ _ _ _).trans (countWeight_symm_first _ _ _ _)

theorem rightAxis_digit_table (a : Fin 3) :
    digitProduct 0 a.succ = a.succ ∧ digitPhase 0 a.succ = 0 ∧
    digitProduct a.succ a.succ = 0 ∧ digitPhase a.succ a.succ = 0 ∧
    digitProduct (a + 1).succ a.succ = (a + 2).succ ∧ digitPhase (a + 1).succ a.succ = 3 ∧
    digitProduct (a + 2).succ a.succ = (a + 1).succ ∧ digitPhase (a + 2).succ a.succ = 1 := by
  fin_cases a <;> decide

theorem countChange_of_ne {n : ℕ} (p : PauliString n) (i : Fin n) (b a : Fin 4)
    (h : p i ≠ a) (hb : b ≠ a) :
    countPauliDigit (Function.update p i b) a = countPauliDigit p a := by
  simpa [h, hb] using countPauliDigit_update p i b a

theorem countChange_add {n : ℕ} (p : PauliString n) (i : Fin n) (a : Fin 4)
    (h : p i ≠ a) : countPauliDigit (Function.update p i a) a = countPauliDigit p a + 1 := by
  simpa [h] using countPauliDigit_update p i a a

theorem countChange_sub {n : ℕ} (p : PauliString n) (i : Fin n) (b a : Fin 4)
    (h : p i = a) (hb : b ≠ a) :
    countPauliDigit (Function.update p i b) a = countPauliDigit p a - 1 := by
  have hh := countPauliDigit_update p i b a
  simp only [h, ite_true, ite_eq_right hb, add_zero] at hh
  omega

theorem countPauliAxis_eq_digit {n : ℕ} (p : PauliString n) (a : Fin 3) :
    countPauliAxis p a = countPauliDigit p a.succ := rfl

theorem countPauliAxis_rotated_total {n : ℕ} (p : PauliString n) (a : Fin 3) :
    countPauliAxis p a + countPauliAxis p (a + 1) + countPauliAxis p (a + 2) =
      (stringSupport p).card := by
  have h := countPauliDigit_nonzero p
  fin_cases a
  · exact h.symm
  · change countPauliAxis p 1 + countPauliAxis p 2 + countPauliAxis p 0 = _
    omega
  · change countPauliAxis p 2 + countPauliAxis p 0 + countPauliAxis p 1 = _
    omega

theorem countPauliDigit_zero {n : ℕ} (p : PauliString n) :
    countPauliDigit p 0 = n - (stringSupport p).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => p i = 0)
  have hsum : countPauliDigit p 0 + (stringSupport p).card = n := by
    simpa [countPauliDigit, stringSupport] using h
  omega

theorem axisDigits_distinct (a : Fin 3) :
    a.succ ≠ (a + 1).succ ∧ a.succ ≠ (a + 2).succ ∧ (a + 1).succ ≠ (a + 2).succ := by
  fin_cases a <;> decide

theorem axisDigits_exhaustive (a : Fin 3) (b : Fin 4) :
    b = 0 ∨ b = a.succ ∨ b = (a + 1).succ ∨ b = (a + 2).succ := by
  fin_cases a <;> fin_cases b <;> decide

theorem sum_by_pauli_digit {n : ℕ} (p : PauliString n) (f : Fin 4 → ℂ) :
    (∑ i, f (p i)) = ∑ b, (countPauliDigit p b : ℂ) * f b := by
  calc
    _ = ∑ i : Fin n, ∑ b : Fin 4, if p i = b then f b else 0 := by simp
    _ = ∑ b : Fin 4, ∑ i : Fin n, if p i = b then f b else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [countPauliDigit_sum_indicator, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : p i = b <;> simp [h]

theorem sum_rotated_pauli_digits (a : Fin 3) (f : Fin 4 → ℂ) :
    (∑ b, f b) = f 0 + f a.succ + f (a + 1).succ + f (a + 2).succ := by
  simp only [Fin.sum_univ_succ]
  fin_cases a
  · change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
    ring
  · change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 2 + f 3 + f 1
    ring
  · change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 3 + f 1 + f 2
    ring

end PauliHierarchy
