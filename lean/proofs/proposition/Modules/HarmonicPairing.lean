import OverlapInvariance

open scoped BigOperators Matrix

namespace PauliHierarchy

noncomputable def overlappingPlacement {I : Type*} [DecidableEq I] {n : ℕ}
    (pattern : Finset I) (sites extra : I → Fin n) : I → Fin n :=
  fun i => if i ∈ pattern then sites i else extra i

noncomputable def overlapWeight {I : Type*} [DecidableEq I] {n : ℕ}
    (p : PauliString n) (axes : I → Fin 3) (extra : I → Fin n) (pattern : Finset I)
    (sites : I → Fin n) : ℂ :=
  densityFunctional (pairingDensity n)
    (pauliStringMatrix p * pauliStringMatrix (placedString (overlappingPlacement pattern sites extra) axes))

theorem overlappingPlacement_injective {I : Type*} [DecidableEq I] {n : ℕ}
    (S : Finset (Fin n)) (pattern : Finset I) (sites extra : I → Fin n)
    (hS : ∀ i, sites i ∈ S ↔ i ∈ pattern) (hExtraS : ∀ i, extra i ∉ S)
    (hSites : Function.Injective sites) (hExtra : Function.Injective extra) :
    Function.Injective (overlappingPlacement pattern sites extra) := by
  intro i j he
  by_cases hi : i ∈ pattern <;> by_cases hj : j ∈ pattern
  · exact hSites (by simpa [overlappingPlacement, hi, hj] using he)
  · have hij : sites i = extra j := by simpa [overlappingPlacement, hi, hj] using he
    exact (hExtraS j (hij ▸ (hS i).mpr hi)).elim
  · have hij : extra i = sites j := by simpa [overlappingPlacement, hi, hj] using he
    exact (hExtraS i (hij.symm ▸ (hS j).mpr hj)).elim
  · exact hExtra (by simpa [overlappingPlacement, hi, hj] using he)

theorem overlapWeight_eq {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : PauliString n) (axes : I → Fin 3) (extra : I → Fin n)
    (hExtra : Function.Injective extra) (hExtraS : ∀ i, extra i ∉ stringSupport p)
    (pattern : Finset I) (sites : I → Fin n) (hSites : Function.Injective sites)
    (hPattern : ∀ i, sites i ∈ stringSupport p ↔ i ∈ pattern) :
    overlapWeight p axes extra pattern sites =
      densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliStringMatrix (placedString sites axes)) := by
  symm
  apply pairing_fixed_overlap (p := p) (axes := axes) (x := sites)
    (y := overlappingPlacement pattern sites extra) hSites
    (overlappingPlacement_injective _ _ _ _ hPattern hExtraS hSites hExtra)
  · intro i
    by_cases hi : i ∈ pattern
    · simp [overlappingPlacement, hi]
    · simp [overlappingPlacement, hi, hExtraS, hPattern]
  · intro i hi
    simp [overlappingPlacement, (hPattern i).mp hi]

theorem overlapWeight_update {I : Type*} [DecidableEq I] {n : ℕ}
    (p : PauliString n) (axes : I → Fin 3) (extra : I → Fin n)
    (pattern : Finset I) {i : I} (hi : i ∉ pattern) (sites : I → Fin n) (v : Fin n) :
    overlapWeight p axes extra pattern (Function.update sites i v) = overlapWeight p axes extra pattern sites := by
  have he : overlappingPlacement pattern (Function.update sites i v) extra =
      overlappingPlacement pattern sites extra := by
    funext j
    by_cases hj : j ∈ pattern
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [overlappingPlacement, hj, Function.update_of_ne hji]
    · simp [overlappingPlacement, hj]
  simp only [overlapWeight, he]

theorem ordered_pairing_sum_patterns {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : PauliString n) (axes : I → Fin 3) (coefficients : PauliString n → ℂ)
    (extra : I → Fin n) (hExtra : Function.Injective extra)
    (hExtraS : ∀ i, extra i ∉ stringSupport p) :
    (∑ sites : I → Fin n, densityFunctional (pairingDensity n)
      (pauliStringMatrix p * pauliStringMatrix (placedString sites axes)) *
      orderedCoefficients axes coefficients sites) =
      ∑ pattern : Finset I, patternSum (stringSupport p) pattern (orderedCoefficients axes coefficients)
        (overlapWeight p axes extra pattern) := by
  classical
  let S := stringSupport p
  let f := orderedCoefficients axes coefficients
  symm
  simp only [patternSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro sites _
  let pattern := Finset.univ.filter (fun i => sites i ∈ S)
  have hsel (i : I) : sites i ∈ S ↔ i ∈ pattern := by simp [pattern]
  rw [Finset.sum_eq_single pattern]
  · rw [ite_eq_left hsel]
    by_cases hi : Function.Injective sites
    · rw [overlapWeight_eq p axes extra hExtra hExtraS pattern sites hi hsel]
    · simp [orderedCoefficients, hi]
  · intro wrong _ hwrong
    apply ite_eq_right
    intro h
    exact hwrong (Finset.ext fun i => (h i).symm.trans (hsel i))
  · simp

theorem ordered_pairing_collapse_patterns {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [NeZero n] (p : PauliString n) (axes : I → Fin 3) (coefficients : PauliString n → ℂ)
    (hcoeff : HarmonicCoefficients (Fintype.card I) coefficients)
    (extra : I → Fin n) (hExtra : Function.Injective extra)
    (hExtraS : ∀ i, extra i ∉ stringSupport p) :
    (∑ sites : I → Fin n, densityFunctional (pairingDensity n)
      (pauliStringMatrix p * pauliStringMatrix (placedString sites axes)) *
      orderedCoefficients axes coefficients sites) =
      ∑ pattern : Finset I, (-1 : ℂ) ^ patternᶜ.card *
        patternSum (stringSupport p) Finset.univ (orderedCoefficients axes coefficients)
          (overlapWeight p axes extra pattern) := by
  classical
  rw [ordered_pairing_sum_patterns p axes coefficients extra hExtra hExtraS]
  apply Finset.sum_congr rfl
  intro pattern _
  exact patternSum_complete _ _ _ _
    (fun i sites => orderedCoefficients_harmonic axes coefficients sites i hcoeff)
    (fun i hi sites v => overlapWeight_update p axes extra pattern hi sites v)

theorem ordered_pairing_zero_of_smaller_support {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [NeZero n] (p : PauliString n) (axes : I → Fin 3)
    (coefficients : PauliString n → ℂ) (hcoeff : HarmonicCoefficients (Fintype.card I) coefficients)
    (hSmall : (stringSupport p).card < Fintype.card I)
    (hFit : (stringSupport p).card + Fintype.card I ≤ n) :
    (∑ sites : I → Fin n, densityFunctional (pairingDensity n)
      (pauliStringMatrix p * pauliStringMatrix (placedString sites axes)) *
      orderedCoefficients axes coefficients sites) = 0 := by
  classical
  let S := stringSupport p
  let V := {i : Fin n // i ∉ S}
  have hV : Fintype.card V = n - S.card := by
    rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin, Fintype.card_coe]
  change S.card + Fintype.card I ≤ n at hFit
  have hc : Fintype.card I ≤ Fintype.card V := by
    rw [hV]
    omega
  obtain ⟨embed⟩ := (Function.Embedding.nonempty_of_card_le hc)
  let extra (i : I) : Fin n := (embed i).val
  have hExtra : Function.Injective extra := fun i j e => embed.injective (Subtype.ext e)
  have hExtraS : ∀ i, extra i ∉ S := fun i => (embed i).property
  rw [ordered_pairing_sum_patterns p axes coefficients extra hExtra hExtraS]
  apply Finset.sum_eq_zero
  intro pattern _
  apply patternSum_zero_of_small_support
  · exact fun i sites => orderedCoefficients_harmonic axes coefficients sites i hcoeff
  · exact fun i hi sites v => overlapWeight_update p axes extra pattern hi sites v
  · intro sites hs
    simp [orderedCoefficients, hs]
  · exact hSmall

end PauliHierarchy
