import WeightedTensorSymmetry

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Topology ComplexOrder
open Filter

namespace PauliHierarchy

theorem tendsto_weightedMonomial (e : Fin 4 →₀ ℕ) :
    Tendsto (fun a : ℝ => weightedMonomial a e) atTop
      (𝓝 (if Even (e 0) ∧ ∀ j : Fin 4, j ≠ 0 → e j = 0 then 1 else 0)) := by
  by_cases he : ∀ j, Even (e j)
  · have hzero :
        e 1 / 2 + e 2 / 2 + e 3 / 2 = 0 ↔ ∀ j : Fin 4, j ≠ 0 → e j = 0 := by
      have hd (j : Fin 4) : e j = 2 * (e j / 2) := by
        obtain ⟨k, hk⟩ := he j
        omega
      constructor
      · intro h j hj
        have h1 := hd 1
        have h2 := hd 2
        have h3 := hd 3
        have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
          fin_cases j <;> decide
        rcases hcases with rfl | rfl | rfl | rfl
        · exact (hj rfl).elim
        · omega
        · omega
        · omega
      · intro h
        simp [h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    simpa only [weightedMonomial, ite_eq_left he, he 0, hzero, true_and] using
      tendsto_weightedEvenMoment (e 0 / 2) (e 1 / 2) (e 2 / 2) (e 3 / 2)
  · have hn : ¬ (Even (e 0) ∧ ∀ j : Fin 4, j ≠ 0 → e j = 0) := by
      rintro ⟨h0, h⟩
      apply he
      intro j
      by_cases hj : j = 0
      · simpa [hj] using h0
      · simp [h j hj]
    simp [weightedMonomial, he, hn]

theorem tensorExponent_limit_condition {I : Type*} [Fintype I] (hEven : Even (Fintype.card I))
    (label : I → Fin 4) :
    (Even (tensorExponent label 0) ∧ ∀ j : Fin 4, j ≠ 0 → tensorExponent label j = 0) ↔
      label = fun _ => 0 := by
  classical
  constructor
  · rintro ⟨_, h⟩
    funext i
    by_contra hi
    have hz := h (label i) hi
    rw [tensorExponent_apply] at hz
    exact Finset.card_ne_zero.mpr ⟨i, by simp⟩ hz
  · intro he
    subst label
    constructor
    · simpa [tensorExponent_apply] using hEven
    · intro j hj
      simp [tensorExponent_apply, Ne.symm hj]

theorem weightedTensor_limit_apply {I : Type*} [Fintype I] [DecidableEq I]
    (hEven : Even (Fintype.card I)) (x y : I → Fin 2) :
    Tendsto (fun a : ℝ => weightedTensor (I := I) a x y) atTop
      (𝓝 ((1 : Matrix (I → Fin 2) (I → Fin 2) ℂ) x y)) := by
  classical
  let f (label : I → Fin 4) := ∏ i, quaternionCoefficient (label i) (x i) (y i)
  have h (label : I → Fin 4) : Tendsto (fun a : ℝ => f label *
      (weightedMonomial a (tensorExponent label) : ℂ)) atTop
      (𝓝 (f label * (if label = (fun _ => 0) then 1 else 0))) := by
    have hreal := tendsto_weightedMonomial (tensorExponent label)
    simp only [tensorExponent_limit_condition hEven label] at hreal
    have hcomplex := (Complex.continuous_ofReal.tendsto _).comp hreal
    by_cases hz : label = fun _ => 0 <;>
      simpa [Function.comp_def, hz] using hcomplex.const_mul (f label)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (I → Fin 4)) (fun i _ => h i)
  have hval : (∑ label : I → Fin 4, f label * (if label = (fun _ => 0) then 1 else 0)) =
      (1 : Matrix (I → Fin 2) (I → Fin 2) ℂ) x y := by
    rw [Finset.sum_eq_single (fun _ => 0)]
    · simp only [ite_true, mul_one, f, quaternionCoefficient]
      have he := congrFun (congrFun (slotProduct_one (ι := I) (Q := Fin 2)) x) y
      exact he
    · intro label _ hl
      simp [hl]
    · simp
  rw [hval] at hsum
  simpa only [weightedTensor_expansion] using hsum

theorem weightedTensor_limit {I : Type*} [Fintype I] [DecidableEq I] (hEven : Even (Fintype.card I)) :
    Tendsto (fun a : ℝ => weightedTensor (I := I) a) atTop (𝓝 1) := by
  let f (a : ℝ) (x y : I → Fin 2) := weightedTensor (I := I) a x y
  let q (x y : I → Fin 2) := (1 : Matrix (I → Fin 2) (I → Fin 2) ℂ) x y
  have hp : Tendsto f atTop (𝓝 q) := tendsto_pi_nhds.mpr fun x =>
    tendsto_pi_nhds.mpr fun y => weightedTensor_limit_apply hEven x y
  have hcont : Continuous (Matrix.of : ((I → Fin 2) → (I → Fin 2) → ℂ) →
      Matrix (I → Fin 2) (I → Fin 2) ℂ) := continuous_id.matrixOf
  exact (hcont.tendsto q).comp hp

theorem weightedTensor_pos {I : Type*} [Fintype I] [DecidableEq I] (hEven : Even (Fintype.card I))
    (a : ℝ) (ha : 0 ≤ a) (h : (Fintype.card I : ℝ) ≤ a + 1) :
    (weightedTensor (I := I) a).PosSemidef := by
  let A (r : ℕ) := weightedTensor (I := I) (a + 2 * (r : ℝ))
  let P (r : ℕ) := casimirStep I (a + 2 * (r : ℝ))
  have h0 : A 0 = weightedTensor a := by simp [A]
  rw [← h0]
  apply positive_backward_recurrence A P
  · intro r
    exact weightedTensor_hermitian _
  · intro r
    apply casimirStep_pos
    · positivity
    · linarith [Nat.cast_nonneg (α := ℝ) r]
  · intro r
    have hn : a + 2 * ((r + 1 : ℕ) : ℝ) = (a + 2 * (r : ℝ)) + 2 := by push_cast; ring
    simp only [A, P, hn]
    exact weightedTensor_step _ (by positivity)
  · have ht : Tendsto (fun r : ℕ => a + 2 * (r : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    exact (weightedTensor_limit hEven).comp ht

end PauliHierarchy
