import EmbeddedTracePolynomial
import RotationTensorCompression

open scoped BigOperators Matrix ComplexOrder
open MvPolynomial

namespace PauliHierarchy

def supportPairSite {n : ℕ} {S : Finset (Fin n)} (out : S ↪ OutsideSupport S)
    (v : S × Fin 2) : Fin n :=
  if v.2 = 0 then v.1.val else (out v.1).val

theorem supportPairSite_injective {n : ℕ} {S : Finset (Fin n)} (out : S ↪ OutsideSupport S) :
    Function.Injective (supportPairSite out) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · have hval : i.val = j.val := by simpa [supportPairSite, hs, ht] using h
    exact Prod.ext (Subtype.ext hval) (hs.trans ht.symm)
  · have hval : i.val = (out j).val := by simpa [supportPairSite, hs, ht] using h
    exact ((out j).property (hval ▸ i.property)).elim
  · have hval : (out i).val = j.val := by simpa [supportPairSite, hs, ht] using h
    exact ((out i).property (hval.symm ▸ j.property)).elim
  · have hval : (out i).val = (out j).val := by simpa [supportPairSite, hs, ht] using h
    have hst : s = t := by omega
    exact Prod.ext (out.injective (Subtype.ext hval)) hst

noncomputable def overlapPatternPolynomial {I : Type*} [Fintype I]
    [DecidableEq I] (pattern : Finset I) (a b : I → Fin 3) : QuaternionPolynomial :=
  ∏ i, if i ∈ pattern then
    digitTraceProductPolynomial (a i).succ (b i).succ * digitTraceProductPolynomial 0 0
  else digitTraceProductPolynomial (a i).succ 0 * digitTraceProductPolynomial 0 (b i).succ

theorem overlapWeight_trace_polynomial {n : ℕ} (S : Finset (Fin n)) (out : S ↪ OutsideSupport S)
    (hFit : 2 * S.card ≤ n) (pattern : Finset S) (a b : S → Fin 3) :
    weightedPolynomial ((n : ℝ) - 2 * (S.card : ℝ)) (overlapPatternPolynomial pattern a b) =
      (weightedEvenMoment ((n : ℝ) - 2 * (S.card : ℝ)) S.card 0 0 0 : ℂ) *
      overlapWeight (placedString Subtype.val a) b (fun i => (out i).val) pattern Subtype.val := by
  classical
  let anchor : (S × Fin 2) ↪ Fin n := ⟨supportPairSite out, supportPairSite_injective out⟩
  let u (i : S) : S × Fin 2 := (i, 0)
  let v (i : S) : S × Fin 2 := (i, if i ∈ pattern then 0 else 1)
  have hu : Function.Injective u := fun _ _ hi => congrArg Prod.fst hi
  have hv : Function.Injective v := fun _ _ hi => congrArg Prod.fst hi
  have huSite : anchor ∘ u = Subtype.val := by funext i; simp [anchor, u, supportPairSite]
  have hvSite : anchor ∘ v =
      overlappingPlacement pattern (fun i : S => i.val) (fun i => (out i).val) := by
    funext i
    by_cases hi : i ∈ pattern <;>
      simp [anchor, v, supportPairSite, overlappingPlacement, hi]
  let p := placedString (anchor ∘ u) a
  let q := placedString (anchor ∘ v) b
  have hout (j : Fin n) (hj : j ∉ Set.range anchor) : p j = 0 ∧ q j = 0 := by
    constructor
    · exact placedString_apply_outside a j (fun ⟨i, h⟩ => hj ⟨u i, h⟩)
    · exact placedString_apply_outside b j (fun ⟨i, h⟩ => hj ⟨v i, h⟩)
  have hp0 (i : S) : p (anchor (i, 0)) = (a i).succ :=
    placedString_apply (anchor.injective.comp hu) a i
  have hp1 (i : S) : p (anchor (i, 1)) = 0 := by
    apply placedString_apply_outside
    rintro ⟨j, hj⟩
    have h := congrArg Prod.snd (anchor.injective hj)
    change (0 : Fin 2) = 1 at h
    contradiction
  have hq (i : S) (t : Fin 2) :
      q (anchor (i, t)) = if t = (if i ∈ pattern then 0 else 1) then (b i).succ else 0 := by
    by_cases ht : t = (if i ∈ pattern then (0 : Fin 2) else 1)
    · rw [ite_eq_left ht, ht]
      exact placedString_apply (anchor.injective.comp hv) b i
    · rw [ite_eq_right ht]
      apply placedString_apply_outside
      rintro ⟨j, hj⟩
      have hh := anchor.injective hj
      have he : j = i := congrArg Prod.fst hh
      subst j
      exact ht (congrArg Prod.snd hh).symm
  have hpoly : (∏ i : S × Fin 2, digitTraceProductPolynomial (p (anchor i)) (q (anchor i))) =
      overlapPatternPolynomial pattern a b := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.prod_univ_two, hp0, hp1, hq]
    by_cases hi : i ∈ pattern <;> simp [hi]
  have hcard : Fintype.card (S × Fin 2) = 2 * S.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  have hpolyMoment := embedded_trace_polynomial anchor p q hcard hFit hout
  rw [hpoly] at hpolyMoment
  simpa only [p, q, huSite, hvSite, overlapWeight] using hpolyMoment

end PauliHierarchy
