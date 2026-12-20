import Mathlib

open Finset
open scoped BigOperators ComplexConjugate

namespace PauliHierarchy

abbrev Letter (n : ℕ) := Fin n × Fin 3
abbrev Word (n : ℕ) := List (Letter n)

def Feasible {n : ℕ} (level : ℕ) (moment : Word n → ℂ) : Prop :=
  moment [] = 1 ∧
    (∀ w : Word n, w.length ≤ 2 * level → moment w.reverse = star (moment w)) ∧
    (∀ (size : ℕ) (words : Fin size → Word n),
      (∀ i, (words i).length ≤ level) → ∀ coefficients : Fin size → ℂ,
        0 ≤ Complex.re (∑ i, ∑ j,
          star (coefficients i) * moment ((words i).reverse ++ words j) * coefficients j)) ∧
    (∀ (leftWord rightWord : Word n), leftWord.length + 2 + rightWord.length ≤ 2 * level →
      ∀ a : Letter n,
        moment (leftWord ++ [a, a] ++ rightWord) = moment (leftWord ++ rightWord)) ∧
    (∀ (leftWord rightWord : Word n), leftWord.length + 2 + rightWord.length ≤ 2 * level →
      ∀ (i : Fin n) (a b : Fin 3), a ≠ b →
        moment (leftWord ++ [(i, a), (i, b)] ++ rightWord) +
          moment (leftWord ++ [(i, b), (i, a)] ++ rightWord) = 0) ∧
    (∀ (leftWord rightWord : Word n), leftWord.length + 2 + rightWord.length ≤ 2 * level →
      ∀ (i j : Fin n) (a b : Fin 3), i ≠ j →
        moment (leftWord ++ [(i, a), (j, b)] ++ rightWord) =
          moment (leftWord ++ [(j, b), (i, a)] ++ rightWord))

noncomputable def objective {n : ℕ} (moment : Word n → ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then
    (1 - ∑ a : Fin 3, (moment [(i, a), (j, a)]).re) / 4 else 0

noncomputable def relaxationValue (n level : ℕ) : ℝ :=
  sSup { value : ℝ | ∃ moment : Word n → ℂ, Feasible level moment ∧ objective moment = value }

noncomputable def exactValue (n : ℕ) : ℝ := ((n : ℝ) + 3) * ((n : ℝ) - 1) / 8

def LinearLevelBound : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 3 ≤ threshold ∧
      ∀ n : ℕ, threshold ≤ n → Odd n →
        ∃ level : ℕ,
          IsLeast {k : ℕ | 1 ≤ k ∧ relaxationValue n k = exactValue n} level ∧
            c * (n : ℝ) ≤ (level : ℝ)

theorem feasible_of_le {n low high : ℕ} {moment : Word n → ℂ}
    (hle : low ≤ high) (feasible : Feasible high moment) : Feasible low moment := by
  rcases feasible with ⟨h0, hstar, hpsd, hsq, hanti, hcom⟩
  have hlevels : 2 * low ≤ 2 * high := Nat.mul_le_mul_left _ hle
  exact ⟨h0, fun w hw => hstar w (hw.trans hlevels),
    fun k ws hw => hpsd k ws (fun i => (hw i).trans hle),
    fun l r h => hsq l r (h.trans hlevels),
    fun l r h => hanti l r (h.trans hlevels),
    fun l r h => hcom l r (h.trans hlevels)⟩

end PauliHierarchy
