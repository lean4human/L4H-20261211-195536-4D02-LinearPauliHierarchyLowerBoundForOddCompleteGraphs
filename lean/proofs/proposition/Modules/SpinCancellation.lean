import SpinCountsBridge

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

def spinForm {n : ℕ} (a : Fin 3) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ i, pauliGate (i, a)

noncomputable def spinContribution (n x y z : ℕ) (a : Fin 3) (b : Fin 4) : ℂ :=
  if b = 0 then (countWeight n (x + 1) y z : ℂ)
  else if b = a.succ then (countWeight n (x - 1) y z : ℂ)
  else if b = (a + 1).succ then -Complex.I * (countWeight n x (y - 1) (z + 1) : ℂ)
  else Complex.I * (countWeight n x (y + 1) (z - 1) : ℂ)

theorem spinContribution_eq {n : ℕ} (p : PauliString n) (i : Fin n) (a : Fin 3) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliGate (i, a)) =
      spinContribution n (countPauliAxis p a) (countPauliAxis p (a + 1))
        (countPauliAxis p (a + 2)) a (p i) := by
  obtain ⟨h01, h02, h12⟩ := axisDigits_distinct a
  obtain ⟨ht0, hp0, hta, hpa, htb, hpb, htc, hpc⟩ := rightAxis_digit_table a
  rw [pauliString_rightLetter, map_smul, pairingDensity_expectation, pairingWeight_rotated _ a]
  simp only [smul_eq_mul, countPauliAxis_eq_digit]
  rcases axisDigits_exhaustive a (p i) with hi | hi | hi | hi
  · rw [hi, ht0, hp0, pow_zero, one_mul]
    rw [countChange_add p i a.succ (hi.trans_ne (Fin.succ_ne_zero a).symm),
      countChange_of_ne p i _ _ (hi.trans_ne (Fin.succ_ne_zero (a + 1)).symm) h01,
      countChange_of_ne p i _ _ (hi.trans_ne (Fin.succ_ne_zero (a + 2)).symm) h02]
    simp [spinContribution]
  · rw [hi, hta, hpa, pow_zero, one_mul]
    rw [countChange_sub p i 0 _ hi (Fin.succ_ne_zero a).symm,
      countChange_of_ne p i _ _ (hi.trans_ne h01) (Fin.succ_ne_zero (a + 1)).symm,
      countChange_of_ne p i _ _ (hi.trans_ne h02) (Fin.succ_ne_zero (a + 2)).symm]
    simp [spinContribution, Fin.succ_ne_zero]
  · rw [hi, htb, hpb, Complex.I_pow_three]
    rw [countChange_of_ne p i _ _ (hi.trans_ne h01.symm) h02.symm,
      countChange_sub p i _ _ hi h12.symm, countChange_add p i _ (hi.trans_ne h12)]
    simp [spinContribution, Fin.succ_ne_zero, h01.symm]
  · rw [hi, htc, hpc, pow_one]
    rw [countChange_of_ne p i _ _ (hi.trans_ne h02.symm) h01.symm,
      countChange_add p i _ (hi.trans_ne h12.symm), countChange_sub p i _ _ hi h12]
    simp [spinContribution, Fin.succ_ne_zero, h02.symm, h12.symm]

theorem pairingDensity_spin_string {n : ℕ} (p : PauliString n) (a : Fin 3)
    (hsize : (stringSupport p).card < n) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p * spinForm a) = 0 := by
  let x := countPauliAxis p a
  let y := countPauliAxis p (a + 1)
  let z := countPauliAxis p (a + 2)
  have htotal : x + y + z = (stringSupport p).card := countPauliAxis_rotated_total p a
  have hlive : x + y + z < n := htotal.trans_lt hsize
  have hcard : countPauliDigit p 0 = n - (x + y + z) := by rw [countPauliDigit_zero, htotal]
  have hcast : (countPauliDigit p 0 : ℂ) = (n : ℂ) - ((x + y + z : ℕ) : ℂ) := by
    rw [hcard, Nat.cast_sub hlive.le]
  have hsame : ((n : ℂ) - ((x + y + z : ℕ) : ℂ)) * (countWeight n (x + 1) y z : ℂ) +
      (x : ℂ) * (countWeight n (x - 1) y z : ℂ) = 0 := by
    exact_mod_cast spin_count_same_cancel n x y z hlive
  have hcross : (y : ℂ) * (countWeight n x (y - 1) (z + 1) : ℂ) =
      (z : ℂ) * (countWeight n x (y + 1) (z - 1) : ℂ) := by
    exact_mod_cast spin_count_cross_cancel n x y z
  obtain ⟨h01, h02, h12⟩ := axisDigits_distinct a
  unfold spinForm
  rw [Finset.mul_sum, map_sum]
  simp_rw [spinContribution_eq]
  change (∑ i, spinContribution n x y z a (p i)) = 0
  rw [sum_by_pauli_digit, sum_rotated_pauli_digits a, hcast]
  simp only [spinContribution, ite_true, Fin.succ_ne_zero, ite_false,
    ite_eq_right h01.symm, ite_eq_right h02.symm, ite_eq_right h12.symm,
    ← countPauliAxis_eq_digit]
  change ((n : ℂ) - ((x + y + z : ℕ) : ℂ)) * (countWeight n (x + 1) y z : ℂ) +
      (x : ℂ) * (countWeight n (x - 1) y z : ℂ) +
      (y : ℂ) * (-Complex.I * (countWeight n x (y - 1) (z + 1) : ℂ)) +
      (z : ℂ) * (Complex.I * (countWeight n x (y + 1) (z - 1) : ℂ)) = 0
  linear_combination hsame - Complex.I * hcross

theorem pairingDensity_spin_word {n : ℕ} (w : Word n) (a : Fin 3)
    (hsize : w.length < n) :
    densityFunctional (pairingDensity n) (matrixWord pauliGate w * spinForm a) = 0 := by
  rw [reduced_word_matrix, Matrix.smul_mul, map_smul,
    pairingDensity_spin_string _ a ((reduced_word_support w).trans_lt hsize), smul_zero]

end PauliHierarchy
