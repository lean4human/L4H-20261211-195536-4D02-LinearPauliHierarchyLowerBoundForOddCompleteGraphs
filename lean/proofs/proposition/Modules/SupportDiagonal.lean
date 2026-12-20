import SupportPairing
import HarmonicPositivityReduction

open scoped BigOperators Matrix Nat ComplexOrder

namespace PauliHierarchy

noncomputable def supportAxes {n : ℕ} (p : PauliString n) (i : stringSupport p) : Fin 3 :=
  (p i.val).pred ((Finset.mem_filter.mp i.property).2)

theorem placedString_supportAxes {n : ℕ} (p : PauliString n) :
    placedString (fun i : stringSupport p => i.val) (supportAxes p) = p := by
  funext i
  by_cases hi : i ∈ stringSupport p
  · exact (placedString_apply Subtype.val_injective _ ⟨i, hi⟩).trans (Fin.succ_pred _ _)
  · have hnot : ¬ ∃ j : stringSupport p, j.val = i := by
      rintro ⟨j, rfl⟩
      exact hi j.property
    rw [placedString_apply_outside _ _ hnot]
    have hp : p i = 0 := by simpa [stringSupport] using hi
    exact hp.symm

noncomputable def exactSupportAxes {n : ℕ} {S : Finset (Fin n)} (p : PauliString n)
    (hp : stringSupport p = S) (i : S) : Fin 3 :=
  supportAxes p ⟨i.val, hp ▸ i.property⟩

theorem placedString_exactSupportAxes {n : ℕ} {S : Finset (Fin n)} (p : PauliString n)
    (hp : stringSupport p = S) :
    placedString (fun i : S => i.val) (exactSupportAxes p hp) = p := by
  subst S
  exact placedString_supportAxes p

noncomputable def effectiveSupportMatrix {n : ℕ} (S : Finset (Fin n))
    (out : S ↪ OutsideSupport S) : Matrix (S → Fin 3) (S → Fin 3) ℂ :=
  fun a b => ∑ pattern : Finset S, (-1 : ℂ) ^ patternᶜ.card *
    overlapWeight (placedString (fun i : S => i.val) a) b (fun i => (out i).val) pattern Subtype.val

theorem collapse_to_support_sum {n d : ℕ} [NeZero n] (p : PauliString n)
    (hp : (stringSupport p).card = d)
    (out : stringSupport p ↪ OutsideSupport (stringSupport p))
    (c : PauliString n → ℂ) (hc : HarmonicCoefficients d c) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliCoefficientSum c) =
      ∑ axes : stringSupport p → Fin 3,
        movedPairing p out axes * c (placedString Subtype.val axes) := by
  classical
  let S := stringSupport p
  let F (q : PauliString n) := densityFunctional (pairingDensity n)
    (pauliStringMatrix p * pauliStringMatrix q) * c q
  let G (q : PauliString n) := if hq : stringSupport q = S then
    movedPairing p out (exactSupportAxes q hq) * c q else 0
  have hF := sum_over_enumerated_strings (n := n) (d := d) F
  have hG := sum_over_enumerated_strings (n := n) (d := d) G
  have heq (axes : Fin d → Fin 3) :
      (∑ sites : Fin d → Fin n, if Function.Injective sites then F (placedString sites axes) else 0) =
      ∑ sites : Fin d → Fin n, if Function.Injective sites then G (placedString sites axes) else 0 := by
    have hcard : Fintype.card (Fin d) = S.card := by simp [S, hp]
    let extra := Fintype.equivOfCardEq (hcard.trans (Fintype.card_coe S).symm)
    let extSite (i : Fin d) : Fin n := (out (extra i)).val
    have hExtra : Function.Injective extSite := fun _ _ h => extra.injective (out.injective (Subtype.ext h))
    have hOutside (i : Fin d) : extSite i ∉ S := (out (extra i)).property
    have hsum := ordered_pairing_collapse_patterns p axes c (by simpa using hc) extSite hExtra hOutside
    have hleft :
        (∑ sites : Fin d → Fin n, if Function.Injective sites then F (placedString sites axes) else 0) =
        ∑ sites : Fin d → Fin n, densityFunctional (pairingDensity n)
          (pauliStringMatrix p * pauliStringMatrix (placedString sites axes)) *
          orderedCoefficients axes c sites := by
      apply Finset.sum_congr rfl
      intro sites _
      by_cases h : Function.Injective sites <;> simp [F, h, orderedCoefficients]
    rw [hleft, hsum]
    simp only [patternSum, Finset.mem_univ, iff_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro sites _
    by_cases hinj : Function.Injective sites
    · let q := placedString sites axes
      by_cases hon : ∀ i, sites i ∈ S
      · let e := placementOnSupport S sites hon hinj hcard
        have hq : stringSupport q = S := by
          rw [support_placedString]
          ext i
          constructor
          · intro hi
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
            exact hon j
          · intro hi
            obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
        have haxes : axes ∘ e.symm = exactSupportAxes q hq := by
          funext i
          have hi : sites (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
          apply Fin.succ_injective
          change (axes (e.symm i)).succ = (supportAxes q _).succ
          rw [supportAxes, Fin.succ_pred]
          exact (placedString_apply hinj axes (e.symm i)).symm.trans (congrArg q hi)
        simp only [show (∀ j, sites j ∈ stringSupport p) from hon, ite_true, hinj,
          orderedCoefficients, G, q, hq, dite_eq_left, ite_true]
        have htrue : ∀ _ : Fin d, True := fun _ => True.intro
        simp only [ite_eq_left htrue]
        refine (show _ = (∑ pattern : Finset (Fin d), (-1 : ℂ) ^ patternᶜ.card *
          overlapWeight p axes extSite pattern sites) * c q from ?_).trans ?_
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro pattern _
          rw [mul_assoc]
        · have hreindex := movedPairing_reindex p out extSite hExtra hOutside e axes
          change (∑ pattern : Finset (Fin d), (-1 : ℂ) ^ patternᶜ.card *
            overlapWeight p axes extSite pattern sites) = _ at hreindex
          rw [hreindex, haxes]
      · have hnot : stringSupport q ≠ S := by
          intro h
          apply hon
          intro i
          rw [← h, support_placedString]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp [hon, hinj, G, q, hnot, S]
    · simp [hinj, orderedCoefficients]
  have hs : (∑ axes : Fin d → Fin 3, ∑ sites : Fin d → Fin n,
      if Function.Injective sites then F (placedString sites axes) else 0) =
      ∑ axes : Fin d → Fin 3, ∑ sites : Fin d → Fin n,
        if Function.Injective sites then G (placedString sites axes) else 0 :=
    Finset.sum_congr rfl (fun axes _ => heq axes)
  rw [hF, hG] at hs
  have hfact : (d ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hFG := mul_left_cancel₀ hfact hs
  have hreduce (H : PauliString n → ℂ)
      (hH : ∀ q, (stringSupport q).card ≠ d → H q = 0) :
      (∑ q : ExactDegreeStrings n d, H q.val) = ∑ q : PauliString n, H q := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun q : PauliString n => (stringSupport q).card = d))
      (by simp) H, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : (stringSupport q).card = d <;> simp [hq, hH q]
  rw [hreduce F (fun q hq => by simp [F, hc.1 q hq]),
      hreduce G (fun q hq => by
        have hn : stringSupport q ≠ S := fun h => hq ((congrArg Finset.card h).trans hp)
        simp [G, hn])] at hFG
  have hFsum : densityFunctional (pairingDensity n) (pauliStringMatrix p * pauliCoefficientSum c) =
      ∑ q, F q := by
    simp only [pauliCoefficientSum, Finset.mul_sum, map_sum, Matrix.mul_smul, map_smul, smul_eq_mul, F]
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  rw [hFsum, hFG]
  let f (axes : S → Fin 3) := placedString (fun i : S => i.val) axes
  have hf (a : S → Fin 3) : stringSupport (f a) = S := by
    rw [support_placedString]
    ext i
    simp
  have he (a : S → Fin 3) : exactSupportAxes (f a) (hf a) = a := by
    funext i
    apply Fin.succ_injective
    change (supportAxes (f a) _).succ = _
    rw [supportAxes, Fin.succ_pred]
    exact placedString_apply Subtype.val_injective a i
  have hfilter : (∑ q : PauliString n, G q) =
      ∑ q ∈ Finset.univ.filter (fun q : PauliString n => stringSupport q = S), G q := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : stringSupport q = S <;> simp [G, hq]
  rw [hfilter]
  refine Finset.sum_bij' (fun q hq => exactSupportAxes q (Finset.mem_filter.mp hq).2)
    (fun a _ => f a) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro a _
    simp [hf]
  · intro q hq
    exact placedString_exactSupportAxes q (Finset.mem_filter.mp hq).2
  · intro a _
    exact he a
  · intro q hq
    have h := (Finset.mem_filter.mp hq).2
    simp only [G, dite_eq_left h]
    change movedPairing p out (exactSupportAxes q h) * c q =
      movedPairing p out (exactSupportAxes q h) * c (placedString Subtype.val (exactSupportAxes q h))
    rw [placedString_exactSupportAxes q h]

end PauliHierarchy
