import OverlapPatternTrace

open scoped BigOperators Matrix ComplexOrder
open MvPolynomial

namespace PauliHierarchy

theorem overlapPolynomialTensor_sum {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → Fin 3) :
    (∏ i, localOverlapPolynomial (a i) (b i)) =
      ∑ pattern : Finset I, (-1 : QuaternionPolynomial) ^ patternᶜ.card *
        overlapPatternPolynomial pattern a b := by
  classical
  let f (i : I) := digitTraceProductPolynomial (a i).succ (b i).succ * digitTraceProductPolynomial 0 0
  let g (i : I) := digitTraceProductPolynomial (a i).succ 0 * digitTraceProductPolynomial 0 (b i).succ
  simp only [localOverlapPolynomial_digits]
  change (∏ i, (f i - g i)) = _
  simp only [sub_eq_add_neg, Fintype.prod_add, Finset.prod_neg]
  apply Finset.sum_congr rfl
  intro pattern _
  have hprod : overlapPatternPolynomial pattern a b =
        (∏ i ∈ pattern, f i) * ∏ i ∈ patternᶜ, g i := by
    let h (i : I) := if i ∈ pattern then f i else g i
    change (∏ i, h i) = _
    rw [← Finset.prod_mul_prod_compl pattern h]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      exact ite_eq_left hi
    · apply Finset.prod_congr rfl
      intro i hi
      exact ite_eq_right (Finset.mem_compl.mp hi)
  rw [hprod]
  ring

theorem effectiveSupportMatrix_weighted {n : ℕ} (S : Finset (Fin n)) (out : S ↪ OutsideSupport S)
    (hFit : 2 * S.card ≤ n) :
    weightedOverlapTensor S ((n : ℝ) - 2 * (S.card : ℝ)) =
      (weightedEvenMoment ((n : ℝ) - 2 * (S.card : ℝ)) S.card 0 0 0) •
        effectiveSupportMatrix S out := by
  classical
  ext a b : 1
  rw [Matrix.smul_apply]
  change weightedPolynomial _ (∏ i, localOverlapPolynomial (a i) (b i)) =
    _ • (∑ pattern : Finset S, (-1 : ℂ) ^ patternᶜ.card *
      overlapWeight (placedString (fun i : S => i.val) a) b (fun i => (out i).val) pattern Subtype.val)
  rw [overlapPolynomialTensor_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro pattern _
  have hcast : (-1 : QuaternionPolynomial) ^ patternᶜ.card = C ((-1 : ℂ) ^ patternᶜ.card) := by
    rw [map_pow, map_neg, map_one]
  rw [hcast, ← smul_eq_C_mul, map_smul, overlapWeight_trace_polynomial S out hFit]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

theorem effectiveSupportMatrix_pos {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (h : 4 * S.card ≤ n + 1) (out : S ↪ OutsideSupport S) :
    (effectiveSupportMatrix S out).PosSemidef := by
  have hFit : 2 * S.card ≤ n := by omega
  let a := (n : ℝ) - 2 * (S.card : ℝ)
  have hcast : (2 : ℝ) * S.card ≤ n := by exact_mod_cast hFit
  have ha : 0 ≤ a := sub_nonneg.mpr hcast
  have hc : (4 : ℝ) * S.card ≤ (n : ℝ) + 1 := by exact_mod_cast h
  have hb : 2 * (Fintype.card (S : Type) : ℝ) ≤ a + 1 := by
    rw [Fintype.card_coe]
    dsimp [a]
    linarith
  have hp := weightedOverlapTensor_pos (I := (S : Type)) a ha hb
  rw [effectiveSupportMatrix_weighted S out hFit] at hp
  let k := weightedEvenMoment a S.card 0 0 0
  have hk : 0 < k := by
    dsimp only [k, weightedEvenMoment]
    simp only [Nat.add_zero, show stepTwoProduct 1 0 = 1 by simp [stepTwoProduct], mul_one]
    exact div_pos (stepTwoProduct_pos (by linarith) _) (stepTwoProduct_pos (by linarith) _)
  have hs := hp.smul (inv_nonneg.mpr hk.le)
  change (k⁻¹ • (k • effectiveSupportMatrix S out)).PosSemidef at hs
  rwa [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at hs

theorem pauliHierarchy_solution : LinearLevelBound :=
  frozen_of_effectiveSupportMatrix (fun _ hn _ S h out => effectiveSupportMatrix_pos hn S h out)

end PauliHierarchy
