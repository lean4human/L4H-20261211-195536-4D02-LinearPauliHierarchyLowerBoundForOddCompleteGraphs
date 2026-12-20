import PolynomialMoments

open scoped BigOperators Topology
open Filter MvPolynomial

namespace PauliHierarchy

theorem stepTwoProduct_add (a : ℝ) (n m : ℕ) :
    stepTwoProduct a (n + m) = stepTwoProduct a n * stepTwoProduct (a + 2 * (n : ℝ)) m := by
  unfold stepTwoProduct
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

theorem tendsto_stepTwoProduct_inv (b : ℝ) (m : ℕ) :
    Tendsto (fun a : ℝ => (stepTwoProduct (a + b) (m + 1))⁻¹) atTop (𝓝 0) := by
  have hf (i : ℕ) : Tendsto (fun a : ℝ => (a + b + 2 * (i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right _ _ tendsto_id).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id))
  have hprod := tendsto_finsetProd (Finset.range (m + 1)) (fun i _ => hf i)
  have hz : (∏ _ ∈ Finset.range (m + 1), (0 : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos _)) rfl
  rw [hz] at hprod
  simpa only [stepTwoProduct, Finset.prod_inv_distrib] using hprod

theorem tendsto_stepTwoProduct_ratio (u v : ℝ) (q : ℕ) :
    Tendsto (fun a : ℝ => stepTwoProduct (a + u) q / stepTwoProduct (a + v) q) atTop (𝓝 1) := by
  induction q with
  | zero => simp [stepTwoProduct]
  | succ q ih =>
    have ht : Tendsto (fun a : ℝ => (a + v + 2 * (q : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right _ _ tendsto_id).comp
        (tendsto_atTop_add_const_right _ _ tendsto_id))
    have hr : Tendsto (fun a : ℝ => (a + u + 2 * (q : ℝ)) / (a + v + 2 * (q : ℝ))) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add (ht.const_mul (u - v))
      rw [mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (-(v + 2 * (q : ℝ)))] with a ha
      have hn : a + v + 2 * (q : ℝ) ≠ 0 := by linarith
      field_simp
      <;> ring
    simpa only [stepTwoProduct_succ, mul_div_mul_comm, mul_one] using ih.mul hr

theorem tendsto_weightedEvenMoment (q x y z : ℕ) :
    Tendsto (fun a : ℝ => weightedEvenMoment a q x y z) atTop
      (𝓝 (if x + y + z = 0 then 1 else 0)) := by
  let s := x + y + z
  have ha : ∀ a : ℝ, weightedEvenMoment a q x y z =
      (stepTwoProduct (a + 1) q / stepTwoProduct (a + 4) q) *
      ((stepTwoProduct 1 x * stepTwoProduct 1 y * stepTwoProduct 1 z) *
        (stepTwoProduct (a + 4 + 2 * (q : ℝ)) s)⁻¹) := by
    intro a
    rw [weightedEvenMoment, show q + x + y + z = q + s by simp [s, add_assoc],
      stepTwoProduct_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp_rw [ha]
  by_cases hs : s = 0
  · have hx : x = 0 := by dsimp [s] at hs; omega
    have hy : y = 0 := by dsimp [s] at hs; omega
    have hz : z = 0 := by dsimp [s] at hs; omega
    simpa [s, hs, hx, hy, hz, stepTwoProduct] using tendsto_stepTwoProduct_ratio 1 4 q
  · obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hi := tendsto_stepTwoProduct_inv (4 + 2 * (q : ℝ)) m
    rw [show x + y + z = s from rfl, ite_eq_right hs]
    have h := (tendsto_stepTwoProduct_ratio 1 4 q).mul
      (hi.const_mul (stepTwoProduct 1 x * stepTwoProduct 1 y * stepTwoProduct 1 z))
    simpa only [hm, ← add_assoc, mul_zero] using h

end PauliHierarchy
