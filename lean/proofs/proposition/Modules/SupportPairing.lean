import StringEnumerations

open scoped BigOperators Matrix

namespace PauliHierarchy

abbrev OutsideSupport {n : ℕ} (S : Finset (Fin n)) := {i : Fin n // i ∉ S}

theorem nonempty_support_embedding {n : ℕ} (S : Finset (Fin n))
    (h : 2 * S.card ≤ n) : Nonempty (S ↪ OutsideSupport S) := by
  classical
  have hc : Fintype.card (OutsideSupport S) = n - S.card := by
    change Fintype.card {i : Fin n // ¬ i ∈ S} = n - S.card
    rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin, Fintype.card_coe]
  apply Function.Embedding.nonempty_of_card_le
  rw [hc, Fintype.card_coe]
  omega

noncomputable def placementOnSupport {I : Type*} [Fintype I] {n : ℕ}
    (S : Finset (Fin n)) (sites : I → Fin n) (h : ∀ i, sites i ∈ S)
    (hi : Function.Injective sites) (hcard : Fintype.card I = S.card) : I ≃ S :=
  Equiv.ofBijective (fun i => ⟨sites i, h i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => hi (congrArg Subtype.val he), by simpa using hcard⟩)

noncomputable def movedPairing {n : ℕ} (p : PauliString n)
    (out : stringSupport p ↪ OutsideSupport (stringSupport p))
    (axes : stringSupport p → Fin 3) : ℂ :=
  ∑ pattern : Finset (stringSupport p), (-1 : ℂ) ^ patternᶜ.card *
    overlapWeight p axes (fun i => (out i).val) pattern Subtype.val

theorem placedString_reindex {I J : Type*} {n : ℕ} (e : I ≃ J)
    (sites : J → Fin n) (h : Function.Injective sites) (axes : J → Fin 3) :
    placedString (sites ∘ e) (axes ∘ e) = placedString sites axes := by
  funext i
  by_cases hi : ∃ j, sites j = i
  · obtain ⟨j, rfl⟩ := hi
    have hj : (sites ∘ e) (e.symm j) = sites j := by simp
    conv_lhs => rw [← hj, placedString_apply (h.comp e.injective)]
    rw [placedString_apply h]
    simp
  · have hn : ¬ ∃ j, (sites ∘ e) j = i := fun ⟨j, hj⟩ => hi ⟨e j, hj⟩
    rw [placedString_apply_outside _ _ hn, placedString_apply_outside _ _ hi]

theorem movedPairing_reindex {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : PauliString n) (out : stringSupport p ↪ OutsideSupport (stringSupport p))
    (extra : I → Fin n) (hExtra : Function.Injective extra)
    (hOutside : ∀ i, extra i ∉ stringSupport p)
    (e : I ≃ stringSupport p) (axes : I → Fin 3) :
    (∑ pattern : Finset I, (-1 : ℂ) ^ patternᶜ.card *
      overlapWeight p axes extra pattern (fun i => (e i).val)) =
      movedPairing p out (axes ∘ e.symm) := by
  classical
  let S := stringSupport p
  let on (i : I) : Fin n := (e i).val
  let ext (i : I) : Fin n := (out (e i)).val
  have hOn : Function.Injective on := fun _ _ h => e.injective (Subtype.ext h)
  have hExt : Function.Injective ext := fun _ _ h => e.injective (out.injective (Subtype.ext h))
  have hOnMem (i : I) : on i ∈ S := (e i).property
  have hExtOut (i : I) : ext i ∉ S := (out (e i)).property
  let patternMap := Equiv.finsetCongr e
  unfold movedPairing
  rw [← patternMap.sum_comp]
  apply Finset.sum_congr rfl
  intro pattern _
  have hmapped (i : I) : e i ∈ patternMap pattern ↔ i ∈ pattern := by
    simp [patternMap, Equiv.finsetCongr]
  have hcard : (patternMap pattern)ᶜ.card = patternᶜ.card := by
    simp [Finset.card_compl, patternMap, Equiv.finsetCongr, Fintype.card_congr e]
  rw [hcard]
  congr 1
  unfold overlapWeight
  let x := overlappingPlacement pattern on extra
  let y := overlappingPlacement pattern on ext
  have hxPattern (i : I) : x i ∈ S ↔ i ∈ pattern := by
    by_cases hi : i ∈ pattern <;> simp [x, overlappingPlacement, hi, hOnMem, hOutside, S]
  have hyPattern (i : I) : y i ∈ S ↔ i ∈ pattern := by
    by_cases hi : i ∈ pattern <;> simp [y, overlappingPlacement, hi, hOnMem, hExtOut]
  have hx : Function.Injective x := by
    intro i j he
    by_cases hi : i ∈ pattern <;> by_cases hj : j ∈ pattern
    · exact hOn (by simpa [x, overlappingPlacement, hi, hj] using he)
    · exact False.elim (hj ((hxPattern j).mp (he ▸ (hxPattern i).mpr hi)))
    · exact False.elim (hi ((hxPattern i).mp (he.symm ▸ (hxPattern j).mpr hj)))
    · exact hExtra (by simpa [x, overlappingPlacement, hi, hj] using he)
  have hy : Function.Injective y := by
    intro i j he
    by_cases hi : i ∈ pattern <;> by_cases hj : j ∈ pattern
    · exact hOn (by simpa [y, overlappingPlacement, hi, hj] using he)
    · exact False.elim (hj ((hyPattern j).mp (he ▸ (hyPattern i).mpr hi)))
    · exact False.elim (hi ((hyPattern i).mp (he.symm ▸ (hyPattern j).mpr hj)))
    · exact hExt (by simpa [y, overlappingPlacement, hi, hj] using he)
  have hp := pairing_fixed_overlap p axes x y hx hy
    (fun i => (hxPattern i).trans (hyPattern i).symm) (by
      intro i hi
      have hm := (hxPattern i).mp hi
      simp [x, y, overlappingPlacement, hm])
  rw [hp]
  congr 2
  let z := overlappingPlacement (patternMap pattern) (fun i : S => i.val) (fun i => (out i).val)
  have hSites : z ∘ e = y := by
    funext i
    simp only [z, y, overlappingPlacement, Function.comp_apply, hmapped, on, ext]
  have hAxes : (axes ∘ e.symm) ∘ e = axes := by
    funext i
    exact congrArg axes (e.symm_apply_apply i)
  have hz : Function.Injective z := by
    have hz' : Function.Injective (z ∘ e) := hSites ▸ hy
    intro i j h
    exact e.symm.injective (hz' (a₁ := e.symm i) (a₂ := e.symm j) (by simpa using h))
  apply congrArg pauliStringMatrix
  simpa only [hSites, hAxes] using placedString_reindex e z hz (axes ∘ e.symm)

end PauliHierarchy
