import PairingDensity

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

def countPauliDigit {n : ℕ} (p : PauliString n) (a : Fin 4) : ℕ :=
  (Finset.univ.filter fun i => p i = a).card

theorem countPauliDigit_sum_indicator {n : ℕ} (p : PauliString n) (a : Fin 4) :
    countPauliDigit p a = ∑ i, if p i = a then 1 else 0 := by
  simp [countPauliDigit]

theorem countPauliDigit_update {n : ℕ} (p : PauliString n) (i : Fin n) (b a : Fin 4) :
    countPauliDigit (Function.update p i b) a + (if p i = a then 1 else 0) =
      countPauliDigit p a + (if b = a then 1 else 0) := by
  rw [countPauliDigit_sum_indicator, countPauliDigit_sum_indicator]
  let f (j : Fin n) : ℕ := if p j = a then 1 else 0
  let g (j : Fin n) : ℕ := if Function.update p i b j = a then 1 else 0
  have hsum : (∑ j ∈ Finset.univ.erase i, g j) = ∑ j ∈ Finset.univ.erase i, f j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [f, g, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∑ j, g j) + f i = (∑ j, f j) + (if b = a then 1 else 0)
  rw [← Finset.sum_erase_add Finset.univ g (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i), hsum]
  simp [g, f, add_right_comm]

theorem countPauliDigit_total {n : ℕ} (p : PauliString n) : (∑ a, countPauliDigit p a) = n := by
  simp_rw [countPauliDigit_sum_indicator]
  rw [Finset.sum_comm]
  simp

theorem countPauliDigit_nonzero {n : ℕ} (p : PauliString n) :
    (stringSupport p).card = countPauliAxis p 0 + countPauliAxis p 1 + countPauliAxis p 2 := by
  have htotal := countPauliDigit_total p
  have hsplit : (stringSupport p).card + countPauliDigit p 0 = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => p i = 0)
    simpa [stringSupport, countPauliDigit, add_comm] using h
  rw [Fin.sum_univ_succ, Fin.sum_univ_three] at htotal
  change countPauliDigit p 0 + (countPauliAxis p 0 + countPauliAxis p 1 + countPauliAxis p 2) = n at htotal
  omega

theorem pauliString_rightLetter {n : ℕ} (p : PauliString n) (i : Fin n) (a : Fin 3) :
    pauliStringMatrix p * pauliGate (i, a) =
      Complex.I ^ digitPhase (p i) a.succ •
        pauliStringMatrix (Function.update p i (digitProduct (p i) a.succ)) := by
  rw [← pauliStringMatrix_letter, pauliStringMatrix_mul]
  have hphase : (∑ j : Fin n, digitPhase (p j) (letterString (i, a) j)) = digitPhase (p i) a.succ := by
    rw [Finset.sum_eq_single i]
    · simp [letterString]
    · intro j _ hj
      simp [letterString, hj, digitPhase]
    · simp
  have hprod : (fun j => digitProduct (p j) (letterString (i, a) j)) =
      Function.update p i (digitProduct (p i) a.succ) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [letterString]
    · simp [letterString, hj, digitProduct_zero]
  rw [hphase, hprod]

end PauliHierarchy
