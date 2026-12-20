import PauliStrings
import AngularTensor
import PairingWeights

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

theorem digitPauli_trace_pair (a b : Fin 4) : (digitPauli a * digitPauli b).trace =
    if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [digitPauli, localPauli, Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

theorem digitPauli_adjoint (a : Fin 4) : (digitPauli a)ᴴ = digitPauli a := by
  fin_cases a <;> simp [digitPauli, localPauli_adjoint]

theorem pauliStringMatrix_adjoint {n : ℕ} (p : PauliString n) :
    (pauliStringMatrix p)ᴴ = pauliStringMatrix p := by
  simp [pauliStringMatrix, slotProduct_adjoint, digitPauli_adjoint]

theorem pauliStringMatrix_trace_pair {n : ℕ} (p q : PauliString n) :
    (pauliStringMatrix p * pauliStringMatrix q).trace = if p = q then (2 : ℂ) ^ n else 0 := by
  classical
  simp only [pauliStringMatrix, slotProduct_mul, slotProduct_trace, digitPauli_trace_pair]
  by_cases hp : p = q
  · subst q
    simp
  · rw [ite_eq_right hp]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def countPauliAxis {n : ℕ} (p : PauliString n) (a : Fin 3) : ℕ :=
  (Finset.univ.filter fun i => p i = a.succ).card

noncomputable def pairingWeight {n : ℕ} (p : PauliString n) : ℝ :=
  if ∀ a : Fin 3, Even (countPauliAxis p a) then
    pairingMoment n (countPauliAxis p 0 / 2) (countPauliAxis p 1 / 2) (countPauliAxis p 2 / 2)
  else 0

noncomputable def pairingDensity (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ p : PauliString n, (pairingWeight p : ℂ) • pauliStringMatrix p

theorem pairingDensity_adjoint (n : ℕ) : (pairingDensity n)ᴴ = pairingDensity n := by
  simp only [pairingDensity, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, pauliStringMatrix_adjoint]
  change conj (((2 : ℂ) ^ n)⁻¹) • ∑ p : PauliString n,
      conj (pairingWeight p : ℂ) • pauliStringMatrix p = _
  simp [map_ofNat]

theorem pairingDensity_expectation {n : ℕ} (p : PauliString n) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p) = (pairingWeight p : ℂ) := by
  classical
  change (pairingDensity n * pauliStringMatrix p).trace = _
  simp only [pairingDensity, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, pauliStringMatrix_trace_pair]
  rw [Finset.sum_eq_single p]
  · have hnz : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    simp [hnz, mul_comm]
  · intro q _ hq
    simp [hq]
  · simp

theorem pairingDensity_unit (n : ℕ) : densityFunctional (pairingDensity n) 1 = 1 := by
  have eqOne : pauliStringMatrix (fun _ : Fin n => 0) = 1 := by
    simp [pauliStringMatrix, digitPauli_zero, slotProduct_one]
  rw [← eqOne, pairingDensity_expectation]
  have hcount (a : Fin 3) : countPauliAxis (fun _ : Fin n => 0) a = 0 := by
    simp [countPauliAxis, (Fin.succ_ne_zero a).symm]
  simp [pairingWeight, hcount, pairingMoment, pairingScale, pairingDenominator, axisPairings,
    Nat.doubleFactorial]

theorem paired_string_count {n : ℕ} (i j : Fin n) (hne : i ≠ j) (a b : Fin 3) :
    countPauliAxis (fun k => digitProduct (letterString (i, a) k) (letterString (j, a) k)) b =
      if a = b then 2 else 0 := by
  classical
  have hstr (k : Fin n) : digitProduct (letterString (i, a) k) (letterString (j, a) k) =
      if k = i ∨ k = j then a.succ else 0 := by
    by_cases hi : k = i
    · subst k
      simp [letterString, hne, digitProduct_zero]
    · by_cases hj : k = j <;> simp [letterString, hi, hj, hne.symm, digitProduct_left_zero]
  unfold countPauliAxis
  by_cases he : a = b
  · subst b
    rw [ite_eq_left rfl]
    have hset : (Finset.univ.filter fun k : Fin n =>
        digitProduct (letterString (i, a) k) (letterString (j, a) k) = a.succ) = {i, j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hstr]
      by_cases hk : k = i ∨ k = j <;> simp [hk, (Fin.succ_ne_zero a).symm]
    rw [hset, Finset.card_pair hne]
  · rw [ite_eq_right he]
    have hset : (Finset.univ.filter fun k : Fin n =>
        digitProduct (letterString (i, a) k) (letterString (j, a) k) = b.succ) = ∅ := by
      ext k
      by_cases hk : k = i ∨ k = j <;> simp [hstr, hk, he, (Fin.succ_ne_zero b).symm]
    rw [hset, Finset.card_empty]

theorem pairingDensity_two_sites {n : ℕ} (i j : Fin n) (hne : i ≠ j) (a : Fin 3) :
    (densityFunctional (pairingDensity n) (matrixWord pauliGate [(i, a), (j, a)])).re =
      -(1 / ((n : ℝ) - 1)) := by
  let p : PauliString n := fun k => digitProduct (letterString (i, a) k) (letterString (j, a) k)
  have hphase : (∑ k : Fin n, digitPhase (letterString (i, a) k) (letterString (j, a) k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : k = i
    · subst k
      simp [digitPhase, letterString, hne]
    · simp [digitPhase, letterString, hi]
  have hm : matrixWord pauliGate [(i, a), (j, a)] = pauliStringMatrix p := by
    simp only [matrixWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← pauliStringMatrix_letter, ← pauliStringMatrix_letter, pauliStringMatrix_mul, hphase, pow_zero,
      one_smul]
  rw [hm, pairingDensity_expectation, Complex.ofReal_re]
  have hcount (b : Fin 3) : countPauliAxis p b = if a = b then 2 else 0 := paired_string_count i j hne a b
  have heven : ∀ b : Fin 3, Even (countPauliAxis p b) := by
    intro b
    rw [hcount]
    split <;> decide
  unfold pairingWeight
  rw [ite_eq_left heven]
  simp only [hcount]
  fin_cases a <;>
    norm_num [pairingMoment, pairingScale, pairingDenominator, axisPairings, Nat.doubleFactorial,
      neg_div, one_div]

end PauliHierarchy
