import DigitOverlapPolynomial
import PairingMomentNormalization
import WeightedTensorSymmetry

open scoped BigOperators Matrix
open MvPolynomial

namespace PauliHierarchy

theorem tensorExponent_total {I : Type*} [Fintype I] (label : I → Fin 4) :
    (∑ j : Fin 4, tensorExponent label j) = Fintype.card I := by
  classical
  simp only [tensorExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp

theorem digitTracePolynomial_tensor {I : Type*} [Fintype I] (label : I → Fin 4) :
    (∏ i, digitTracePolynomial (label i)) =
      monomial (tensorExponent label) (Complex.I ^ (Fintype.card I - tensorExponent label 0)) := by
  classical
  have hc : (∏ i : I, if label i = 0 then (1 : ℂ) else Complex.I) =
      Complex.I ^ (Fintype.card I - tensorExponent label 0) := by
    let s := Finset.univ.filter fun i => label i = 0
    have hcard : s.card = tensorExponent label 0 := (tensorExponent_apply label 0).symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => label i = 0)]
    have h1 :
        (∏ i ∈ Finset.univ.filter (fun i => label i = 0), if label i = 0 then (1 : ℂ) else Complex.I) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      exact ite_eq_left ((Finset.mem_filter.mp hi).2)
    have h2 :
        (∏ i ∈ Finset.univ.filter (fun i => ¬ label i = 0), if label i = 0 then (1 : ℂ) else Complex.I) =
        ∏ _ ∈ Finset.univ.filter (fun i => ¬ label i = 0), Complex.I := by
      apply Finset.prod_congr rfl
      intro i hi
      exact ite_eq_right ((Finset.mem_filter.mp hi).2)
    rw [h1, h2, Finset.prod_const, one_mul]
    have he : (Finset.univ.filter (fun i => ¬ label i = 0) : Finset I) = sᶜ := by
      ext i
      simp [s]
    rw [he, Finset.card_compl, hcard]
  simp only [digitTracePolynomial, C_mul_X_eq_monomial, ← monomial_sum_prod, tensorExponent, hc]

noncomputable def axisTraceMoment {I : Type*} [Fintype I] (n : ℕ) (label : I → Fin 4) : ℝ :=
  if ∀ j : Fin 3, Even (tensorExponent label j.succ) then
    pairingMoment n (tensorExponent label 1 / 2) (tensorExponent label 2 / 2) (tensorExponent label 3 / 2)
  else 0

theorem weightedDigitTrace_tensor {I : Type*} [Fintype I] (n d : ℕ)
    (hcard : Fintype.card I = 2 * d) (hFit : 2 * d ≤ n) (label : I → Fin 4) :
    weightedPolynomial ((n : ℝ) - 2 * (d : ℝ)) (∏ i, digitTracePolynomial (label i)) =
      (weightedEvenMoment ((n : ℝ) - 2 * (d : ℝ)) d 0 0 0 : ℂ) * (axisTraceMoment n label : ℂ) := by
  classical
  let e := tensorExponent label
  have htotal : e 0 + e 1 + e 2 + e 3 = 2 * d := by
    have h := tensorExponent_total label
    rw [hcard] at h
    simpa [e, Fin.sum_univ_succ, add_assoc] using h
  rw [digitTracePolynomial_tensor, weightedPolynomial_monomial]
  change Complex.I ^ (Fintype.card I - e 0) *
      (weightedMonomial ((n : ℝ) - 2 * (d : ℝ)) e : ℂ) = _
  by_cases he : ∀ j : Fin 3, Even (e j.succ)
  · have h1 : Even (e 1) := he 0
    have h2 : Even (e 2) := he 1
    have h3 : Even (e 3) := he 2
    have h0 : Even (e 0) := by
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h2
      obtain ⟨z, hz⟩ := h3
      exact ⟨d - x - y - z, by omega⟩
    have hall (j : Fin 4) : Even (e j) := by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
      rcases hc with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hdouble (j : Fin 4) : e j = 2 * (e j / 2) := by
      obtain ⟨r, hr⟩ := hall j
      omega
    have hq := hdouble 0
    have hx := hdouble 1
    have hy := hdouble 2
    have hz := hdouble 3
    let q := e 0 / 2
    let x := e 1 / 2
    let y := e 2 / 2
    let z := e 3 / 2
    have hs : q + x + y + z = d := by dsimp [q, x, y, z]; omega
    have hi : Fintype.card I - e 0 = 2 * (x + y + z) := by dsimp [x, y, z]; omega
    have hw := weightedEvenMoment_axis_ratio n d q x y z hFit hs
    let a := (n : ℝ) - 2 * (d : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; exact sub_nonneg.mpr (by exact_mod_cast hFit)
    have hn : weightedEvenMoment a d 0 0 0 ≠ 0 := by
      unfold weightedEvenMoment
      simp only [Nat.add_zero, show stepTwoProduct 1 0 = 1 by simp [stepTwoProduct], mul_one]
      exact div_ne_zero (stepTwoProduct_pos (by linarith) _).ne' (stepTwoProduct_pos (by linarith) _).ne'
    have heq := (div_eq_iff hn).mp hw
    have haxis : axisTraceMoment n label = pairingMoment n x y z := by
      exact ite_eq_left he
    simp only [weightedMonomial, ite_eq_left (fun j => hall j), haxis, hi, pow_mul, Complex.I_sq,
      pairingMoment, pairingScale]
    change (-1 : ℂ) ^ (x + y + z) * (weightedEvenMoment a q x y z : ℂ) = _
    rw [heq]
    push_cast
    ring
  · have hn : ¬ ∀ j : Fin 4, Even (e j) := fun h => he (fun j => h j.succ)
    have hz : axisTraceMoment n label = 0 := ite_eq_right he
    simp only [weightedMonomial, ite_eq_right hn, hz, Complex.ofReal_zero, mul_zero]

end PauliHierarchy
