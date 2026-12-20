import StringEnumerations

open scoped BigOperators Matrix Nat

namespace PauliHierarchy

theorem harmonic_pairing_zero_of_smaller_support {n d : ℕ} [NeZero n] (p : PauliString n)
    (c : PauliString n → ℂ) (hc : HarmonicCoefficients d c)
    (hSmall : (stringSupport p).card < d) (hFit : (stringSupport p).card + d ≤ n) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliCoefficientSum c) = 0 := by
  classical
  let F (q : PauliString n) := densityFunctional (pairingDensity n)
    (pauliStringMatrix p * pauliStringMatrix q) * c q
  have hs := sum_over_enumerated_strings (n := n) (d := d) F
  have hzero (axes : Fin d → Fin 3) :
      (∑ sites : Fin d → Fin n, if Function.Injective sites then F (placedString sites axes) else 0) = 0 := by
    have h := ordered_pairing_zero_of_smaller_support p axes c
      (by simpa using hc) (by simpa using hSmall) (by simpa using hFit)
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro sites _
    by_cases hi : Function.Injective sites <;> simp [hi, F, orderedCoefficients]
  simp only [hzero, Finset.sum_const_zero] at hs
  have hfact : (d ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
  have ht : (∑ q : ExactDegreeStrings n d, F q.val) = 0 :=
    (mul_eq_zero.mp hs.symm).resolve_left hfact
  unfold pauliCoefficientSum
  simp only [Finset.mul_sum, map_sum, Matrix.mul_smul, map_smul, smul_eq_mul]
  suffices h : (∑ q : PauliString n, F q) = 0 by
    simpa only [F, mul_comm] using h
  have hf : (∑ q ∈ Finset.univ.filter (fun q : PauliString n => (stringSupport q).card = d), F q) =
      ∑ q : ExactDegreeStrings n d, F q.val := Finset.sum_subtype _ (by simp) _
  rw [← hf, Finset.sum_filter] at ht
  convert ht using 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : (stringSupport q).card = d
  · simp [hq]
  · simp [hq, F, hc.1 q hq]

theorem harmonic_pairing_cross_degree {n d e : ℕ} [NeZero n]
    (a b : PauliString n → ℂ) (ha : HarmonicCoefficients e a) (hb : HarmonicCoefficients d b)
    (hlt : e < d) (hFit : e + d ≤ n) :
    densityFunctional (pairingDensity n) ((pauliCoefficientSum a)ᴴ * pauliCoefficientSum b) = 0 := by
  classical
  unfold pauliCoefficientSum
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, pauliStringMatrix_adjoint,
    Finset.sum_mul, map_sum, Matrix.smul_mul, map_smul]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : (stringSupport p).card = e
  · change star (a p) • densityFunctional (pairingDensity n)
      (pauliStringMatrix p * pauliCoefficientSum b) = 0
    rw [harmonic_pairing_zero_of_smaller_support p b hb (hp ▸ hlt) (hp ▸ hFit), smul_zero]
  · simp [ha.1 p hp]

end PauliHierarchy
