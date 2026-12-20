import SpinCountsBridge

open scoped BigOperators Matrix

namespace PauliHierarchy

theorem countPauliAxis_sitePermutation {n : ℕ} (p : PauliString n) (e : Equiv.Perm (Fin n))
    (a : Fin 3) : countPauliAxis (p ∘ e) a = countPauliAxis p a := by
  rw [countPauliAxis_eq_digit, countPauliAxis_eq_digit, countPauliDigit_sum_indicator,
    countPauliDigit_sum_indicator]
  exact Equiv.sum_comp e (fun i => if p i = a.succ then 1 else 0)

theorem pairingWeight_sitePermutation {n : ℕ} (p : PauliString n) (e : Equiv.Perm (Fin n)) :
    pairingWeight (p ∘ e) = pairingWeight p := by
  unfold pairingWeight
  simp only [countPauliAxis_sitePermutation]

theorem pairing_sitePermutation {n : ℕ} (p q : PauliString n) (e : Equiv.Perm (Fin n)) :
    densityFunctional (pairingDensity n) (pauliStringMatrix (p ∘ e) * pauliStringMatrix (q ∘ e)) =
    densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliStringMatrix q) := by
  simp only [pauliStringMatrix_mul, map_smul, pairingDensity_expectation]
  change Complex.I ^ (∑ i, digitPhase (p (e i)) (q (e i))) •
      (pairingWeight ((fun i => digitProduct (p i) (q i)) ∘ e) : ℂ) =
    Complex.I ^ (∑ i, digitPhase (p i) (q i)) •
      (pairingWeight (fun i => digitProduct (p i) (q i)) : ℂ)
  rw [pairingWeight_sitePermutation, Equiv.sum_comp e (fun i => digitPhase (p i) (q i))]

end PauliHierarchy
