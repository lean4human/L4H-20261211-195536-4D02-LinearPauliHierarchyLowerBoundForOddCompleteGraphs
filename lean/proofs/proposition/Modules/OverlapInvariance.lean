import OrderedHarmonic
import PairingSitePermutation

open scoped BigOperators Matrix

namespace PauliHierarchy

theorem injections_related_by_permutation {I V : Type*} [Fintype I] [Fintype V]
    (x y : I → V) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ e : Equiv.Perm V, ∀ i, e (x i) = y i := by
  classical
  let ex := Equiv.ofInjective x hx
  let ey := Equiv.ofInjective y hy
  let f := ex.symm.trans ey
  have hcard : Fintype.card (Set.range x) = Fintype.card (Set.range y) :=
    Fintype.card_congr f
  have hc : Fintype.card {v // v ∉ Set.range x} = Fintype.card {v // v ∉ Set.range y} := by
    simp only [Fintype.card_subtype_compl, hcard]
  let g := Fintype.equivOfCardEq hc
  let e := (Equiv.Set.sumCompl (Set.range x)).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.Set.sumCompl (Set.range y)))
  refine ⟨e, fun i => ?_⟩
  have hi : (Equiv.Set.sumCompl (Set.range x)).symm (x i) = Sum.inl (ex i) := by
    apply (Equiv.Set.sumCompl (Set.range x)).injective
    simp [ex]
  simp [e, hi, f, ex, ey]
  rfl

theorem placedString_comp_permutation {I : Type*} {n : ℕ} (x y : I → Fin n)
    (hx : Function.Injective x) (hy : Function.Injective y) (axes : I → Fin 3)
    (e : Equiv.Perm (Fin n)) (he : ∀ i, e (x i) = y i) :
    placedString y axes ∘ e = placedString x axes := by
  funext v
  change placedString y axes (e v) = placedString x axes v
  by_cases hv : ∃ j, x j = v
  · obtain ⟨j, rfl⟩ := hv
    rw [he, placedString_apply hy, placedString_apply hx]
  · have h : ¬ ∃ j, y j = e v := by
      rintro ⟨j, hj⟩
      exact hv ⟨j, e.injective ((he j).trans hj)⟩
    rw [placedString_apply_outside axes _ h, placedString_apply_outside axes _ hv]

theorem pairing_fixed_overlap {I : Type*} [Fintype I] {n : ℕ}
    (p : PauliString n) (axes : I → Fin 3) (x y : I → Fin n)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hm : ∀ i, x i ∈ stringSupport p ↔ y i ∈ stringSupport p)
    (heq : ∀ i, x i ∈ stringSupport p → x i = y i) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliStringMatrix (placedString x axes)) =
      densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliStringMatrix (placedString y axes)) := by
  classical
  let S := stringSupport p
  let R := {i : I // x i ∉ S}
  let V := {j : Fin n // j ∉ S}
  let xt (i : R) : V := ⟨x i.val, i.property⟩
  let yt (i : R) : V := ⟨y i.val, fun h => i.property ((hm i.val).mpr h)⟩
  have hxt : Function.Injective xt := fun _ _ h => Subtype.ext (hx (congrArg Subtype.val h))
  have hyt : Function.Injective yt := fun _ _ h => Subtype.ext (hy (congrArg Subtype.val h))
  obtain ⟨ep, hep⟩ := injections_related_by_permutation xt yt hxt hyt
  let e : Equiv.Perm (Fin n) := ep.extendDomain (Equiv.refl V)
  have hfix (j : Fin n) (h : j ∈ S) : e j = j :=
    ep.extendDomain_apply_not_subtype (Equiv.refl V) (not_not_intro h)
  have hrepl (i : I) : e (x i) = y i := by
    by_cases hi : x i ∈ S
    · exact (hfix _ hi).trans (heq i hi)
    · change ep.extendDomain (Equiv.refl V) ((Equiv.refl V) (xt ⟨i, hi⟩)) = _
      rw [Equiv.Perm.extendDomain_apply_image]
      exact congrArg Subtype.val (hep ⟨i, hi⟩)
  have hp : p ∘ e = p := by
    funext j
    change p (e j) = p j
    by_cases hj : j ∈ S
    · rw [hfix j hj]
    · have hej : e j ∉ S := by
        intro h
        exact hj ((e.injective (hfix _ h)).symm ▸ h)
      have hl : p (e j) = 0 := by simpa [S, stringSupport] using hej
      have hr : p j = 0 := by simpa [S, stringSupport] using hj
      rw [hl, hr]
  have hs := placedString_comp_permutation x y hx hy axes e hrepl
  simpa only [hp, hs] using pairing_sitePermutation p (placedString y axes) e

end PauliHierarchy
