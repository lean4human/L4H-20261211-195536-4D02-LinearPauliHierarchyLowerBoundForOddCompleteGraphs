import WeightedMomentLimit
import PairingWeights

open scoped BigOperators

namespace PauliHierarchy

theorem stepTwoProduct_axisPairings (r : ℕ) :
    stepTwoProduct 1 r = (axisPairings r : ℝ) := by
  induction r with
  | zero => norm_num [stepTwoProduct, axisPairings, Nat.doubleFactorial]
  | succ r ih =>
    rw [stepTwoProduct_succ, ih, axisPairings_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring

theorem stepTwoProduct_pairingDenominator (n r : ℕ) :
    stepTwoProduct ((n : ℝ) - 2 * (r : ℝ) + 1) r = pairingDenominator n r := by
  induction r with
  | zero => simp [stepTwoProduct, pairingDenominator]
  | succ r ih =>
    rw [stepTwoProduct_shift, pairingDenominator]
    push_cast
    rw [show (n : ℝ) - 2 * ((r : ℝ) + 1) + 1 + 2 = (n : ℝ) - 2 * (r : ℝ) + 1 by ring, ih]
    ring

theorem weightedEvenMoment_axis_ratio (n d q x y z : ℕ) (hFit : 2 * d ≤ n)
    (hcounts : q + x + y + z = d) :
    weightedEvenMoment ((n : ℝ) - 2 * (d : ℝ)) q x y z /
      weightedEvenMoment ((n : ℝ) - 2 * (d : ℝ)) d 0 0 0 =
      (axisPairings x : ℝ) * (axisPairings y : ℝ) * (axisPairings z : ℝ) /
        pairingDenominator n (x + y + z) := by
  let a := (n : ℝ) - 2 * (d : ℝ)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr (by exact_mod_cast hFit)
  change weightedEvenMoment a q x y z / weightedEvenMoment a d 0 0 0 = _
  have hfactor : stepTwoProduct (a + 1) d =
      stepTwoProduct (a + 1) q * pairingDenominator n (x + y + z) := by
    have hsum : d = q + (x + y + z) := by omega
    conv_lhs => rw [hsum, stepTwoProduct_add]
    have hcast : (q : ℝ) + (x : ℝ) + (y : ℝ) + (z : ℝ) = d := by exact_mod_cast hcounts
    rw [show a + 1 + 2 * (q : ℝ) = (n : ℝ) - 2 * ((x + y + z : ℕ) : ℝ) + 1 by
      dsimp [a]; push_cast; linarith, stepTwoProduct_pairingDenominator]
  have htop : stepTwoProduct (a + 1) q ≠ 0 := (stepTwoProduct_pos (by linarith) _).ne'
  have hden : stepTwoProduct (a + 4) d ≠ 0 := (stepTwoProduct_pos (by linarith) _).ne'
  have hpair : pairingDenominator n (x + y + z) ≠ 0 :=
    (pairingDenominator_pos (by omega)).ne'
  simp only [weightedEvenMoment, hcounts, Nat.add_zero, show stepTwoProduct 1 0 = 1 by simp [stepTwoProduct],
    mul_one, hfactor, stepTwoProduct_axisPairings]
  field_simp

end PauliHierarchy
