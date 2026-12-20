import FirstUpper
import AxisParity

open scoped BigOperators

namespace PauliHierarchy

noncomputable def axisSquare {n : ℕ} (moment : Word n → ℂ) (a : Fin 3) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (moment [(i, a), (j, a)]).re

theorem objective_eq_axis_squares {n level : ℕ} {moment : Word n → ℂ}
    (hlevel : 1 ≤ level) (feasible : Feasible level moment) :
    objective moment = (n : ℝ) * ((n : ℝ) + 2) / 8 -
      (∑ a : Fin 3, axisSquare moment a) / 8 := by
  have hlen : 2 ≤ 2 * level := by omega
  have haxis (a : Fin 3) : axisSquare moment a =
      2 * upperTriangle (fun i j => (moment [(i, a), (j, a)]).re) + (n : ℝ) := by
    have hsym (i j : Fin n) :
        (moment [(i, a), (j, a)]).re = (moment [(j, a), (i, a)]).re := by
      have h := axis_moment_perm feasible a (List.Perm.swap i j []) [] [] (by simpa using hlen)
      exact (congrArg Complex.re h).symm
    unfold axisSquare
    rw [sum_symmetric _ hsym]
    have hdiag (i : Fin n) : (moment [(i, a), (i, a)]).re = 1 := by
      have h := axis_moment_cancel feasible a i [] [] (by simpa using hlen)
      simpa [axisWord, feasible.1] using congrArg Complex.re h
    simp [hdiag]
  rw [objective_eq_triangle]
  simp only [haxis, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem objective_le_exact_of_axis_lower {n level : ℕ} {moment : Word n → ℂ}
    (hlevel : 1 ≤ level) (feasible : Feasible level moment)
    (lower : ∀ a, 1 ≤ axisSquare moment a) : objective moment ≤ exactValue n := by
  have hsum : (3 : ℝ) ≤ ∑ a : Fin 3, axisSquare moment a := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => lower a)
  rw [objective_eq_axis_squares hlevel feasible]
  unfold exactValue
  nlinarith

theorem objective_eq_exact_of_axis_eq {n level : ℕ} {moment : Word n → ℂ}
    (hlevel : 1 ≤ level) (feasible : Feasible level moment)
    (axes : ∀ a, axisSquare moment a = 1) : objective moment = exactValue n := by
  rw [objective_eq_axis_squares hlevel feasible]
  simp only [axes, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one]
  unfold exactValue
  ring

end PauliHierarchy
