import HarmonicOrthogonality
import PairingPositivityReduction

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

def HarmonicPositive (n d : ℕ) : Prop :=
  ∀ c : PauliString n → ℂ, HarmonicCoefficients d c →
    0 ≤ (densityFunctional (pairingDensity n) ((pauliCoefficientSum c)ᴴ * pauliCoefficientSum c)).re

theorem pairing_adjoint_swap {n : ℕ} (A B : PauliOperator n) :
    star (densityFunctional (pairingDensity n) (Aᴴ * B)) =
      densityFunctional (pairingDensity n) (Bᴴ * A) := by
  rw [← densityFunctional_star _ (pairingDensity_adjoint n), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem pairing_positive_of_harmonic {n k : ℕ} [NeZero n] (hFit : 2 * k ≤ n)
    (hdiag : ∀ d ≤ k, HarmonicPositive n d) : PairingPositive n k := by
  classical
  intro size words hshort weights
  let A : PauliOperator n := ∑ i, weights i • matrixWord pauliGate (words i)
  change 0 ≤ (densityFunctional (pairingDensity n) (Aᴴ * A)).re
  have hA : A ∈ wordSpan n k := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨words i, hshort i, rfl⟩
  obtain ⟨c, hc, hdec⟩ := wordSpan_harmonic_decomposition (k := k) le_rfl (by omega) hA
  let P (i : Fin (k + 1)) := pauliCoefficientSum (c i)
  let B : PauliOperator n := ∑ i, P i
  have hB : B ∈ wordSpan n k := by
    apply Submodule.sum_mem
    intro i _
    apply sum_degree_mem_wordSpan
    intro q hq
    exact (hc i).1 q (by have := i.isLt; omega)
  have hquad : densityFunctional (pairingDensity n) (Aᴴ * A) =
      densityFunctional (pairingDensity n) (Bᴴ * B) := by
    have hfirst := hdec A hA
    have hsecond := congrArg star (hdec B hB)
    change star (densityFunctional (pairingDensity n) (Bᴴ * A)) =
      star (densityFunctional (pairingDensity n) (Bᴴ * B)) at hsecond
    rw [pairing_adjoint_swap, pairing_adjoint_swap] at hsecond
    exact hfirst.trans hsecond
  rw [hquad]
  have hoff (i j : Fin (k + 1)) (hne : i ≠ j) :
      densityFunctional (pairingDensity n) ((P i)ᴴ * P j) = 0 := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact harmonic_pairing_cross_degree _ _ (hc i) (hc j) hij (by have := i.isLt; have := j.isLt; omega)
    · have he := harmonic_pairing_cross_degree _ _ (hc j) (hc i) hji (by have := i.isLt; have := j.isLt; omega)
      rw [← pairing_adjoint_swap, he, star_zero]
  have hs : densityFunctional (pairingDensity n) (Bᴴ * B) =
      ∑ i, densityFunctional (pairingDensity n) ((P i)ᴴ * P i) := by
    simp only [B, Matrix.conjTranspose_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      exact hoff i j hji.symm
    · simp
  rw [hs, ← Complex.reCLM_apply, map_sum]
  exact Finset.sum_nonneg fun i _ => hdiag i (by have := i.isLt; omega) (c i) (hc i)

theorem frozen_of_harmonic_positive
    (positive : ∀ n d : ℕ, 3 ≤ n → Odd n → 4 * d ≤ n + 1 → HarmonicPositive n d) :
    LinearLevelBound := by
  apply frozen_of_pairing_positive
  intro n k hn ho hk hw
  let _ : NeZero n := ⟨by omega⟩
  exact pairing_positive_of_harmonic (by omega) (fun d hd => positive n d hn ho (by omega))

end PauliHierarchy
