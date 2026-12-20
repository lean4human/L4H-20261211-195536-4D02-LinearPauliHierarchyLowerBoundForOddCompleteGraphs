import PairingWeights

namespace PauliHierarchy

noncomputable def countWeight (n x y z : ℕ) : ℝ :=
  if x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 then pairingMoment n (x / 2) (y / 2) (z / 2) else 0

theorem countWeight_symm_first (n x y z : ℕ) :
    countWeight n x y z = countWeight n y x z := by
  unfold countWeight
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> by_cases hz : z % 2 = 0 <;>
    simp [hx, hy, hz]
  unfold pairingMoment
  rw [Nat.add_comm (x / 2) (y / 2)]
  ring

theorem countWeight_symm_last (n x y z : ℕ) :
    countWeight n x y z = countWeight n x z y := by
  unfold countWeight
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> by_cases hz : z % 2 = 0 <;>
    simp [hx, hy, hz, pairingMoment, Nat.add_right_comm (x / 2) (y / 2) (z / 2)]
  ring

theorem spin_count_same_cancel (n x y z : ℕ) (hsize : x + y + z < n) :
    ((n : ℝ) - ((x + y + z : ℕ) : ℝ)) * countWeight n (x + 1) y z +
      (x : ℝ) * countWeight n (x - 1) y z = 0 := by
  by_cases hy : y % 2 = 0
  · by_cases hz : z % 2 = 0
    · by_cases hx : x % 2 = 0
      · have hxplus : (x + 1) % 2 ≠ 0 := by omega
        by_cases hx0 : x = 0
        · simp [hx0, countWeight]
        · have hxminus : (x - 1) % 2 ≠ 0 := by omega
          simp [countWeight, hxminus, hxplus]
      · let X := x / 2
        let Y := y / 2
        let Z := z / 2
        have hxs : x = 2 * X + 1 := by dsimp [X]; omega
        have hys : y = 2 * Y := by dsimp [Y]; omega
        have hzs : z = 2 * Z := by dsimp [Z]; omega
        have hplus : (x + 1) / 2 = X + 1 := by dsimp [X]; omega
        have hminus : (x - 1) / 2 = X := by dsimp [X]; omega
        have hpe : (x + 1) % 2 = 0 := by omega
        have hme : (x - 1) % 2 = 0 := by omega
        have hstep := pairingMoment_same_axis_cancel (n := n) (x := X) (y := Y) (z := Z) (by omega)
        rw [show x + y + z = 2 * (X + Y + Z) + 1 by omega, show (x : ℝ) = 2 * (X : ℝ) + 1 by exact_mod_cast hxs]
        simp only [countWeight, hpe, hme, hy, hz, true_and, ite_true, hplus, hminus]
        push_cast
        simpa only [X, Y, Z, Nat.cast_add] using hstep
    · simp [countWeight, hz]
  · simp [countWeight, hy]

theorem spin_count_cross_cancel (n x y z : ℕ) :
    (y : ℝ) * countWeight n x (y - 1) (z + 1) =
      (z : ℝ) * countWeight n x (y + 1) (z - 1) := by
  by_cases hx : x % 2 = 0
  · by_cases hy : y % 2 = 0
    · have hyplus : (y + 1) % 2 ≠ 0 := by omega
      by_cases hy0 : y = 0
      · simp [hy0, countWeight]
      · have hyminus : (y - 1) % 2 ≠ 0 := by omega
        simp [countWeight, hyminus, hyplus]
    · by_cases hz : z % 2 = 0
      · have hzplus : (z + 1) % 2 ≠ 0 := by omega
        by_cases hz0 : z = 0
        · simp [hz0, countWeight]
        · have hzminus : (z - 1) % 2 ≠ 0 := by omega
          simp [countWeight, hzminus, hzplus]
      · let X := x / 2
        let Y := y / 2
        let Z := z / 2
        have hyR : (y : ℝ) = 2 * (Y : ℝ) + 1 := by
          have h : y = 2 * Y + 1 := by dsimp [Y]; omega
          exact_mod_cast h
        have hzR : (z : ℝ) = 2 * (Z : ℝ) + 1 := by
          have h : z = 2 * Z + 1 := by dsimp [Z]; omega
          exact_mod_cast h
        have hyp : (y + 1) / 2 = Y + 1 := by dsimp [Y]; omega
        have hym : (y - 1) / 2 = Y := by dsimp [Y]; omega
        have hzp : (z + 1) / 2 = Z + 1 := by dsimp [Z]; omega
        have hzm : (z - 1) / 2 = Z := by dsimp [Z]; omega
        have hp : (y + 1) % 2 = 0 ∧ (y - 1) % 2 = 0 ∧ (z + 1) % 2 = 0 ∧ (z - 1) % 2 = 0 := by omega
        simp only [countWeight, hx, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, true_and, ite_true,
          hyp, hym, hzp, hzm, hyR, hzR]
        have hscale : X + Y + (Z + 1) = X + (Y + 1) + Z := by omega
        have hcross : (2 * (Y : ℝ) + 1) * (axisPairings Y : ℝ) * (axisPairings (Z + 1) : ℝ) =
            (2 * (Z : ℝ) + 1) * (axisPairings (Y + 1) : ℝ) * (axisPairings Z : ℝ) := by
          exact_mod_cast pairingMoment_cross_axis_cancel Y Z
        unfold pairingMoment
        rw [hscale]
        linear_combination (pairingScale n (X + (Y + 1) + Z) * (axisPairings X : ℝ)) * hcross
  · simp [countWeight, hx]

end PauliHierarchy
