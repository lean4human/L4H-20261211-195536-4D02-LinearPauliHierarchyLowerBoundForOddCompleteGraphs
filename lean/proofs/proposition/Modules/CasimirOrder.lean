import Mathlib

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology
open Filter

namespace PauliHierarchy

theorem positive_backward_recurrence {I : Type*} [Fintype I] [DecidableEq I]
    (A P : ℕ → Matrix I I ℂ) (hA : ∀ r, (A r).IsHermitian)
    (hP : ∀ r, (P r).PosSemidef) (hStep : ∀ r, A r = P r * A (r + 1))
    (hLimit : Tendsto A atTop (𝓝 1)) : (A 0).PosSemidef := by
  have hclose := (Metric.tendsto_atTop.1 hLimit) 1 zero_lt_one
  obtain ⟨N, hN⟩ := hclose
  have hdiff : IsSelfAdjoint ((1 : Matrix I I ℂ) - A N) := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    exact Matrix.isHermitian_one.sub (hA N)
  have hnorm : ‖(1 : Matrix I I ℂ) - A N‖ ≤ 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact (hN N le_rfl).le
  have hAlg : algebraMap ℝ (Matrix I I ℂ) ‖(1 : Matrix I I ℂ) - A N‖ ≤ 1 := by
    rw [← map_one (algebraMap ℝ (Matrix I I ℂ)), ← sub_nonneg, ← map_sub]
    exact algebraMap_nonneg (Matrix I I ℂ) (sub_nonneg.mpr hnorm)
  have hBase : 0 ≤ A N := by
    have hz := hdiff.le_algebraMap_norm_self.trans hAlg
    simpa using (sub_le_iff_le_add'.mp hz)
  have hBack (r : ℕ) (hn : 0 ≤ A (r + 1)) : 0 ≤ A r := by
    have hHermP := (hP r).1
    have hComm : Commute (P r) (A (r + 1)) := by
      have hStar := (hA r).eq
      rw [hStep r, Matrix.conjTranspose_mul, hHermP.eq, (hA (r + 1)).eq] at hStar
      exact hStar.symm
    rw [hStep]
    exact hComm.mul_nonneg (hP r).nonneg hn
  have retreat (steps r : ℕ) (h : 0 ≤ A (r + steps)) : 0 ≤ A r := by
    induction steps generalizing r with
    | zero => simpa using h
    | succ steps ih =>
      apply hBack
      apply ih
      rwa [show r + 1 + steps = r + steps.succ by omega]
  exact Matrix.nonneg_iff_posSemidef.mp (retreat N 0 (by simpa using hBase))

theorem sub_involution_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℂ) (hHerm : S.IsHermitian) (hSquare : S * S = 1) :
    (1 - S).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix I I ℂ) - S)
  have heq : (1 - S)ᴴ * (1 - S) = (2 : ℝ) • (1 - S) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHerm.eq, sub_mul, mul_sub, mul_sub,
      one_mul, one_mul, mul_one, hSquare]
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, add_smul, one_smul]
    abel
  rw [heq] at h
  have hh := h.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hh

end PauliHierarchy
