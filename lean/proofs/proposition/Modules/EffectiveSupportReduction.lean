import SupportDiagonal

open scoped BigOperators Matrix ComplexOrder

namespace PauliHierarchy

theorem placedString_val_support {n : ℕ} (S : Finset (Fin n)) (axes : S → Fin 3) :
    stringSupport (placedString Subtype.val axes) = S := by
  classical
  rw [support_placedString]
  ext i
  simp

theorem exactSupportAxes_placedString {n : ℕ} (S : Finset (Fin n)) (axes : S → Fin 3) :
    exactSupportAxes (placedString Subtype.val axes) (placedString_val_support S axes) = axes := by
  funext i
  apply Fin.succ_injective
  change (supportAxes (placedString Subtype.val axes) _).succ = _
  rw [supportAxes, Fin.succ_pred]
  exact placedString_apply Subtype.val_injective axes i

theorem effectiveSupportMatrix_row {n d : ℕ} [NeZero n] {S : Finset (Fin n)} (hS : S.card = d)
    (out : S ↪ OutsideSupport S) (c : PauliString n → ℂ) (hc : HarmonicCoefficients d c)
    (p : PauliString n) (hp : stringSupport p = S) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliCoefficientSum c) =
      ∑ axes : S → Fin 3, effectiveSupportMatrix S out (exactSupportAxes p hp) axes *
        c (placedString Subtype.val axes) := by
  subst S
  have hrow := collapse_to_support_sum p hS out c hc
  refine hrow.trans (Finset.sum_congr rfl ?_)
  intro axes _
  apply congrArg (fun z : ℂ => z * c (placedString Subtype.val axes))
  unfold movedPairing effectiveSupportMatrix
  apply Finset.sum_congr rfl
  intro pattern _
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ patternᶜ.card * z)
  exact congrArg (fun q : PauliString n =>
    overlapWeight q axes (fun i => (out i).val) pattern Subtype.val)
    (placedString_exactSupportAxes p rfl).symm

theorem harmonic_positive_of_support_matrix {n d : ℕ} [NeZero n] (hFit : 2 * d ≤ n)
    (hPos : ∀ S : Finset (Fin n), S.card = d → ∀ out, (effectiveSupportMatrix S out).PosSemidef) :
    HarmonicPositive n d := by
  classical
  intro c hc
  let row (p : PauliString n) := star (c p) * densityFunctional (pairingDensity n)
    (pauliStringMatrix p * pauliCoefficientSum c)
  have hSum : densityFunctional (pairingDensity n) ((pauliCoefficientSum c)ᴴ * pauliCoefficientSum c) =
      ∑ p, row p := by
    conv_lhs => unfold pauliCoefficientSum
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, pauliStringMatrix_adjoint,
      Finset.sum_mul, map_sum, Matrix.smul_mul, map_smul, smul_eq_mul, row, pauliCoefficientSum]
  rw [hSum, ← Fintype.sum_fiberwise stringSupport row, ← Complex.reCLM_apply, map_sum]
  apply Finset.sum_nonneg
  intro S _
  have hfilter : (∑ p ∈ Finset.univ.filter (fun p : PauliString n => stringSupport p = S), row p) =
      ∑ p : {p : PauliString n // stringSupport p = S}, row p.val :=
    Finset.sum_subtype _ (by simp) row
  rw [← hfilter]
  by_cases hS : S.card = d
  · obtain ⟨out⟩ := nonempty_support_embedding S (by omega)
    let v (axes : S → Fin 3) := c (placedString Subtype.val axes)
    let M := effectiveSupportMatrix S out
    have hp : (0 : ℂ) ≤ star v ⬝ᵥ (M *ᵥ v) :=
      (hPos S hS out).dotProduct_mulVec_nonneg v
    have he :
        (∑ p ∈ Finset.univ.filter (fun p : PauliString n => stringSupport p = S), row p) =
          star v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.sum_bij' (fun p hp => exactSupportAxes p (Finset.mem_filter.mp hp).2)
        (fun a _ => placedString Subtype.val a) ?_ ?_ ?_ ?_ ?_
      · simp
      · intro a _
        simp [placedString_val_support]
      · intro p hp
        exact placedString_exactSupportAxes p (Finset.mem_filter.mp hp).2
      · intro a _
        exact exactSupportAxes_placedString S a
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [row, effectiveSupportMatrix_row hS out c hc p h, M, v]
        change star (c p) * _ = star (c (placedString Subtype.val (exactSupportAxes p h))) * _
        rw [placedString_exactSupportAxes p h]
    rw [he]
    exact (Complex.nonneg_iff.mp hp).1
  · have hz :
        (∑ p ∈ Finset.univ.filter (fun p : PauliString n => stringSupport p = S), row p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2
      have hc0 := hc.1 p (show (stringSupport p).card ≠ d by rw [hh]; exact hS)
      simp [row, hc0]
    rw [hz]
    simp

theorem frozen_of_effectiveSupportMatrix
    (positive : ∀ n : ℕ, 3 ≤ n → Odd n → ∀ S : Finset (Fin n), 4 * S.card ≤ n + 1 →
      ∀ out, (effectiveSupportMatrix S out).PosSemidef) :
    LinearLevelBound := by
  apply frozen_of_harmonic_positive
  intro n d hn ho hwindow
  let _ : NeZero n := ⟨by omega⟩
  apply harmonic_positive_of_support_matrix (by omega)
  intro S hS out
  exact positive n hn ho S (by omega) out

end PauliHierarchy
