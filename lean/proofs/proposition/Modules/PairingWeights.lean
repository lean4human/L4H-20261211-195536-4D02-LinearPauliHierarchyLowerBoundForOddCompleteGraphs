import Mathlib

namespace PauliHierarchy

noncomputable def pairingDenominator (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => pairingDenominator n r * ((n : ℝ) - (2 * (r : ℝ) + 1))

noncomputable def pairingScale (n r : ℕ) : ℝ := (-1 : ℝ) ^ r / pairingDenominator n r

theorem pairingDenominator_pos {n r : ℕ} (h : 2 * r ≤ n) : 0 < pairingDenominator n r := by
  induction r with
  | zero => norm_num [pairingDenominator]
  | succ r ih =>
    have hstep : 2 * r + 1 < n := by omega
    have hR : 2 * (r : ℝ) + 1 < n := by exact_mod_cast hstep
    rw [pairingDenominator]
    exact mul_pos (ih (by omega)) (sub_pos.mpr hR)

theorem pairingScale_succ_mul {n r : ℕ} (h : 2 * (r + 1) ≤ n) :
    ((n : ℝ) - (2 * (r : ℝ) + 1)) * pairingScale n (r + 1) = -pairingScale n r := by
  have hD := pairingDenominator_pos (n := n) (r := r) (by omega)
  have hn : 2 * r + 1 < n := by omega
  have hnR : 2 * (r : ℝ) + 1 < n := by exact_mod_cast hn
  rw [pairingScale, pairingScale, pairingDenominator, pow_succ]
  field_simp [hD.ne', (sub_pos.mpr hnR).ne']

def axisPairings (r : ℕ) : ℕ := (2 * r - 1).doubleFactorial

theorem axisPairings_succ (r : ℕ) : axisPairings (r + 1) = (2 * r + 1) * axisPairings r := by
  unfold axisPairings
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.doubleFactorial_add_one]

noncomputable def pairingMoment (n x y z : ℕ) : ℝ :=
  pairingScale n (x + y + z) * (axisPairings x : ℝ) * (axisPairings y : ℝ) * (axisPairings z : ℝ)

theorem pairingMoment_same_axis_cancel {n x y z : ℕ} (h : 2 * (x + y + z + 1) ≤ n) :
    ((n : ℝ) - (2 * ((x + y + z : ℕ) : ℝ) + 1)) * pairingMoment n (x + 1) y z +
      (2 * (x : ℝ) + 1) * pairingMoment n x y z = 0 := by
  simp only [pairingMoment, show x + 1 + y + z = x + y + z + 1 by omega, axisPairings_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hstep := pairingScale_succ_mul h
  push_cast at hstep
  linear_combination ((2 * (x : ℝ) + 1) * (axisPairings x : ℝ) * (axisPairings y : ℝ) *
    (axisPairings z : ℝ)) * hstep

theorem pairingMoment_cross_axis_cancel (x y : ℕ) :
    (2 * x + 1) * axisPairings x * axisPairings (y + 1) =
      (2 * y + 1) * axisPairings (x + 1) * axisPairings y := by
  rw [axisPairings_succ y, axisPairings_succ x]
  ring

end PauliHierarchy
