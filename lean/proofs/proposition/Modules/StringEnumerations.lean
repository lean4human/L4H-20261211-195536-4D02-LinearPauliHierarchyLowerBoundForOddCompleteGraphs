import HarmonicPairing
import HarmonicDecomposition

open scoped BigOperators Matrix Nat

namespace PauliHierarchy

abbrev ExactDegreeStrings (n d : ℕ) := {p : PauliString n // (stringSupport p).card = d}

abbrev StringEnumerations (n d : ℕ) :=
  Σ p : ExactDegreeStrings n d, Fin d ≃ (stringSupport p.val : Type)

noncomputable def enumerationSite {n d : ℕ} (e : StringEnumerations n d) :
    {sites : Fin d → Fin n // Function.Injective sites} :=
  ⟨fun i => (e.2 i).val, fun _ _ h => e.2.injective (Subtype.ext h)⟩

noncomputable def enumerationAxes {n d : ℕ} (e : StringEnumerations n d) : Fin d → Fin 3 :=
  fun i => (e.1.val (e.2 i).val).pred (by
    have hi : (e.2 i).val ∈ stringSupport e.1.val := (e.2 i).property
    exact (Finset.mem_filter.mp hi).2)

theorem placedString_enumeration {n d : ℕ} (e : StringEnumerations n d) :
    placedString (enumerationSite e).val (enumerationAxes e) = e.1.val := by
  funext i
  by_cases hi : i ∈ stringSupport e.1.val
  · obtain ⟨j, hj⟩ := e.2.surjective ⟨i, hi⟩
    change e.2 j = ⟨i, hi⟩ at hj
    have hs : (enumerationSite e).val j = i := congrArg Subtype.val hj
    calc
      _ = (enumerationAxes e j).succ := by
        rw [← hs, placedString_apply (enumerationSite e).property]
      _ = e.1.val i := by simp [enumerationAxes, hj]
  · have hout : ¬ ∃ j, (enumerationSite e).val j = i := by
      rintro ⟨j, rfl⟩
      exact hi (e.2 j).property
    rw [placedString_apply_outside _ _ hout]
    have he : e.1.val i = 0 := by simpa [stringSupport] using hi
    exact he.symm

noncomputable def coloredEnumerationEquiv (n d : ℕ) :
    StringEnumerations n d ≃ ({sites : Fin d → Fin n // Function.Injective sites} × (Fin d → Fin 3)) :=
  Equiv.ofBijective (fun e => (enumerationSite e, enumerationAxes e)) (by
    constructor
    · rintro ⟨p, e⟩ ⟨q, f⟩ h
      have hsites := congrArg Prod.fst h
      have haxes := congrArg Prod.snd h
      change enumerationSite ⟨p, e⟩ = enumerationSite ⟨q, f⟩ at hsites
      change enumerationAxes ⟨p, e⟩ = enumerationAxes ⟨q, f⟩ at haxes
      have hpq : p = q := by
        apply Subtype.ext
        rw [← placedString_enumeration ⟨p, e⟩, ← placedString_enumeration ⟨q, f⟩, hsites, haxes]
      subst q
      have hef : e = f := by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact congrFun (congrArg Subtype.val hsites) i
      subst f
      rfl
    · rintro ⟨⟨sites, hinj⟩, axes⟩
      let p := placedString sites axes
      have hp : (stringSupport p).card = d := by
        rw [support_placedString, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let g (i : Fin d) : stringSupport p := ⟨sites i, by
        rw [support_placedString]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      let e := Equiv.ofBijective g ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
        intro j
        have hj := j.property
        change j.val ∈ (stringSupport p) at hj
        have himage : j.val ∈ Finset.univ.image sites :=
          (congrArg (fun s : Finset (Fin n) => j.val ∈ s) (support_placedString sites axes)).mp hj
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himage
        exact ⟨i, Subtype.ext hi⟩⟩
      refine ⟨⟨⟨p, hp⟩, e⟩, ?_⟩
      apply Prod.ext
      · rfl
      · funext i
        apply Fin.succ_injective
        have hnonzero : p (sites i) ≠ 0 := by
          change placedString sites axes (sites i) ≠ 0
          rw [placedString_apply hinj]
          exact Fin.succ_ne_zero _
        change ((p (sites i)).pred hnonzero).succ = (axes i).succ
        rw [Fin.succ_pred]
        exact placedString_apply hinj axes i)

theorem sum_over_enumerated_strings {n d : ℕ} (F : PauliString n → ℂ) :
    (∑ axes : Fin d → Fin 3, ∑ sites : Fin d → Fin n,
      if Function.Injective sites then F (placedString sites axes) else 0) =
      (d ! : ℂ) * ∑ p : ExactDegreeStrings n d, F p.val := by
  classical
  have hsum := (coloredEnumerationEquiv n d).sum_comp
    (fun x => F (placedString x.1.val x.2))
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, coloredEnumerationEquiv] at hsum
  change (∑ p : ExactDegreeStrings n d, ∑ e : Fin d ≃ (stringSupport p.val : Type),
      F (placedString (enumerationSite ⟨p, e⟩).val (enumerationAxes ⟨p, e⟩))) =
    ∑ sites : {sites : Fin d → Fin n // Function.Injective sites}, ∑ axes : Fin d → Fin 3,
      F (placedString sites.val axes) at hsum
  simp only [placedString_enumeration, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard (p : ExactDegreeStrings n d) :
      Fintype.card (Fin d ≃ (stringSupport p.val : Type)) = d ! := by
    have hc : Fintype.card (Fin d) = Fintype.card (stringSupport p.val : Type) := by
      rw [Fintype.card_fin, Fintype.card_coe, p.property]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin]
  simp_rw [hcard, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  refine Eq.trans ?_ hsum.symm
  apply Finset.sum_congr rfl
  intro axes _
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

end PauliHierarchy
