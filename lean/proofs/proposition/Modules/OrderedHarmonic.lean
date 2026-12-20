import HarmonicDegree
import HarmonicPatterns

open scoped BigOperators Matrix

namespace PauliHierarchy

noncomputable def placedString {I : Type*} {n : ℕ} (sites : I → Fin n) (axes : I → Fin 3) :
    PauliString n := by
  classical
  exact fun i => if h : ∃ j, sites j = i then (axes h.choose).succ else 0

theorem placedString_apply {I : Type*} {n : ℕ} {sites : I → Fin n}
    (injective : Function.Injective sites) (axes : I → Fin 3) (j : I) :
    placedString sites axes (sites j) = (axes j).succ := by
  classical
  unfold placedString
  have hj : ∃ t, sites t = sites j := ⟨j, rfl⟩
  rw [dite_eq_left hj]
  exact congrArg (fun j => (axes j).succ) (injective hj.choose_spec)

theorem placedString_apply_outside {I : Type*} {n : ℕ} {sites : I → Fin n}
    (axes : I → Fin 3) (i : Fin n) (hi : ¬ ∃ j, sites j = i) :
    placedString sites axes i = 0 := by
  classical
  simp [placedString, hi]

theorem support_placedString {I : Type*} [Fintype I] {n : ℕ}
    (sites : I → Fin n) (axes : I → Fin 3) :
    stringSupport (placedString sites axes) = Finset.univ.image sites := by
  classical
  ext i
  simp only [stringSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  by_cases hi : ∃ j, sites j = i
  · simp [placedString, hi]
  · simp [placedString, hi]

noncomputable def orderedCoefficients {I : Type*} {n : ℕ}
    (axes : I → Fin 3) (coefficients : PauliString n → ℂ) (sites : I → Fin n) : ℂ := by
  classical
  exact if Function.Injective sites then coefficients (placedString sites axes) else 0

theorem update_injective_iff {I : Type*} [DecidableEq I] {n : ℕ} (sites : I → Fin n) (j : I)
    (v : Fin n) (hrest : Function.Injective (fun i : {i : I // i ≠ j} => sites i.val)) :
    Function.Injective (Function.update sites j v) ↔ ¬ ∃ i : {i : I // i ≠ j}, sites i.val = v := by
  constructor
  · intro hinj h
    obtain ⟨⟨i, hi⟩, hiv⟩ := h
    exact hi (hinj (by simpa [Function.update_of_ne hi] using hiv))
  · intro hout i k heq
    by_cases hi : i = j
    · subst i
      by_contra hk
      exact hout ⟨⟨k, Ne.symm hk⟩, by simpa [Function.update_of_ne (Ne.symm hk)] using heq.symm⟩
    · by_cases hk : k = j
      · subst k
        exact (hout ⟨⟨i, hi⟩, by simpa [Function.update_of_ne hi] using heq⟩).elim
      · exact congrArg Subtype.val (hrest (a₁ := ⟨i, hi⟩) (a₂ := ⟨k, hk⟩)
          (by simpa [Function.update_of_ne hi, Function.update_of_ne hk] using heq))

theorem orderedCoefficients_harmonic {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (axes : I → Fin 3) (coefficients : PauliString n → ℂ) (sites : I → Fin n) (j : I)
    (hcoeff : HarmonicCoefficients (Fintype.card I) coefficients) :
    (∑ v : Fin n, orderedCoefficients axes coefficients (Function.update sites j v)) = 0 := by
  classical
  let oldSites (i : {i : I // i ≠ j}) := sites i.val
  let oldAxes (i : {i : I // i ≠ j}) := axes i.val
  let p := placedString oldSites oldAxes
  by_cases hrest : Function.Injective oldSites
  · have hdeg : (stringSupport p).card + 1 = Fintype.card I := by
      rw [support_placedString, Finset.card_image_of_injective _ hrest, Finset.card_univ]
      rw [Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
      omega
    have hsite (v : Fin n) : (Function.Injective (Function.update sites j v)) ↔ p v = 0 := by
      rw [update_injective_iff sites j v hrest]
      by_cases hv : ∃ i, oldSites i = v
      · simp [p, placedString, hv, oldSites] at hv ⊢
      · simp [p, placedString, hv, oldSites]
    have hupdate (v : Fin n) (hv : p v = 0) :
        placedString (Function.update sites j v) axes = Function.update p v (axes j).succ := by
      let upd := Function.update sites j v
      have hinj : Function.Injective upd := (hsite v).mpr hv
      funext i
      by_cases hi : i = v
      · subst i
        simpa [upd] using placedString_apply hinj axes j
      · rw [Function.update_of_ne hi]
        by_cases hlive : ∃ t, oldSites t = i
        · obtain ⟨t, rfl⟩ := hlive
          have hleft := placedString_apply hinj axes t.val
          have hright := placedString_apply hrest oldAxes t
          simpa [p, upd, oldSites, oldAxes, Function.update_of_ne t.property] using hleft.trans hright.symm
        · have hnot : ¬ ∃ t, upd t = i := by
            rintro ⟨t, ht⟩
            by_cases he : t = j
            · subst t
              exact hi (by simpa [upd] using ht.symm)
            · exact hlive ⟨⟨t, he⟩, by simpa [upd, oldSites, Function.update_of_ne he] using ht⟩
          change placedString upd axes i = placedString oldSites oldAxes i
          rw [placedString_apply_outside axes i hnot, placedString_apply_outside oldAxes i hlive]
    have hsum (v : Fin n) : orderedCoefficients axes coefficients (Function.update sites j v) =
        if p v = 0 then coefficients (insertAxis (p, axes j) v) else 0 := by
      by_cases hv : p v = 0
      · simp [orderedCoefficients, (hsite v).mpr hv, hupdate v hv, hv, insertAxis]
      · simp [orderedCoefficients, mt (hsite v).mp hv, hv]
    simp_rw [hsum]
    rw [← Finset.sum_filter]
    exact hcoeff.2 p (axes j) hdeg
  · apply Finset.sum_eq_zero
    intro v _
    have hinj : ¬ Function.Injective (Function.update sites j v) := by
      intro h
      apply hrest
      intro i k heq
      apply Subtype.ext
      apply h
      simpa [oldSites, Function.update_of_ne i.property, Function.update_of_ne k.property] using heq
    simp [orderedCoefficients, hinj]

end PauliHierarchy
