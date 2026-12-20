import DigitTraceMoments
import EffectiveSupportReduction
import SpinCountsBridge

open scoped BigOperators Matrix
open MvPolynomial

namespace PauliHierarchy

theorem sum_on_embedding {I J R : Type*} [Fintype I] [Fintype J] [AddCommMonoid R]
    (e : I ↪ J) (f : J → R) (hf : ∀ j, j ∉ Set.range e → f j = 0) :
    (∑ j, f j) = ∑ i, f (e i) := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  exact hf j (by
    rintro ⟨i, rfl⟩
    exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem embedded_trace_polynomial {I : Type*} [Fintype I] {n d : ℕ}
    (anchor : I ↪ Fin n) (p q : PauliString n)
    (hcard : Fintype.card I = 2 * d) (hFit : 2 * d ≤ n)
    (hout : ∀ j, j ∉ Set.range anchor → p j = 0 ∧ q j = 0) :
    weightedPolynomial ((n : ℝ) - 2 * (d : ℝ))
      (∏ i : I, digitTraceProductPolynomial (p (anchor i)) (q (anchor i))) =
      (weightedEvenMoment ((n : ℝ) - 2 * (d : ℝ)) d 0 0 0 : ℂ) *
        densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliStringMatrix q) := by
  classical
  let digits (j : Fin n) := digitProduct (p j) (q j)
  let phase (j : Fin n) := digitPhase (p j) (q j)
  have hD j (hj : j ∉ Set.range anchor) : digits j = 0 := by
    obtain ⟨hp, hq⟩ := hout j hj
    simp [digits, hp, hq, digitProduct_zero]
  have hphase : (∑ j, phase j) = ∑ i, phase (anchor i) := sum_on_embedding anchor phase (by
    intro j hj
    obtain ⟨hp, hq⟩ := hout j hj
    simp [phase, hp, hq, digitPhase])
  let label := digits ∘ anchor
  have hcount (a : Fin 3) : tensorExponent label a.succ = countPauliAxis digits a := by
    rw [tensorExponent_apply, countPauliAxis_eq_digit, countPauliDigit_sum_indicator,
      Finset.card_eq_sum_ones, Finset.sum_filter]
    apply (sum_on_embedding anchor (fun j => if digits j = a.succ then 1 else 0) ?_).symm
    intro j hj
    simp [hD j hj, (Fin.succ_ne_zero a).symm]
  have hmoment : axisTraceMoment n label = pairingWeight digits := by
    have h1 : tensorExponent label 1 = countPauliAxis digits 0 := hcount 0
    have h2 : tensorExponent label 2 = countPauliAxis digits 1 := hcount 1
    have h3 : tensorExponent label 3 = countPauliAxis digits 2 := hcount 2
    simp only [axisTraceMoment, pairingWeight, hcount, h1, h2, h3]
  change weightedPolynomial ((n : ℝ) - 2 * (d : ℝ))
    (∏ i : I, C (Complex.I ^ phase (anchor i)) * digitTracePolynomial (label i)) = _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← smul_eq_C_mul,
    map_smul, weightedDigitTrace_tensor n d hcard hFit label, hmoment, ← hphase]
  rw [pauliStringMatrix_mul, map_smul, pairingDensity_expectation]
  change Complex.I ^ (∑ i, phase i) • (_ * (pairingWeight digits : ℂ)) = _
  simp only [smul_eq_mul]
  ring

end PauliHierarchy
