import Mathlib

def wishpool_target_prop : Prop :=
  let relaxationValue : ℕ → ℕ → ℝ := fun n level =>
    let Letter := Fin n × Fin 3
    let Word := List Letter
    let feasible : (Word → ℂ) → Prop := fun moment =>
      moment [] = 1 ∧
      (∀ w : Word, w.length ≤ 2 * level →
        moment w.reverse = star (moment w)) ∧
      (∀ (size : ℕ) (words : Fin size → Word),
        (∀ i, (words i).length ≤ level) → ∀ coefficients : Fin size → ℂ,
          0 ≤ Complex.re (Finset.univ.sum fun i : Fin size =>
            Finset.univ.sum fun j : Fin size =>
              star (coefficients i) * moment ((words i).reverse ++ words j) *
                coefficients j)) ∧
      (∀ (leftWord rightWord : Word), leftWord.length + 2 + rightWord.length ≤ 2 * level →
        ∀ a : Letter,
          moment (leftWord ++ [a, a] ++ rightWord) = moment (leftWord ++ rightWord)) ∧
      (∀ (leftWord rightWord : Word), leftWord.length + 2 + rightWord.length ≤ 2 * level →
        ∀ (i : Fin n) (a b : Fin 3), a ≠ b →
          moment (leftWord ++ [(i, a), (i, b)] ++ rightWord) +
            moment (leftWord ++ [(i, b), (i, a)] ++ rightWord) = 0) ∧
      (∀ (leftWord rightWord : Word), leftWord.length + 2 + rightWord.length ≤ 2 * level →
        ∀ (i j : Fin n) (a b : Fin 3), i ≠ j →
          moment (leftWord ++ [(i, a), (j, b)] ++ rightWord) =
            moment (leftWord ++ [(j, b), (i, a)] ++ rightWord))
    let objective : (Word → ℂ) → ℝ := fun moment =>
      Finset.univ.sum fun i : Fin n =>
        Finset.univ.sum fun j : Fin n =>
          if i < j then
            (1 - (Finset.univ.sum fun a : Fin 3 =>
              Complex.re (moment [(i, a), (j, a)]))) / 4
          else 0
    sSup { value : ℝ | ∃ moment : Word → ℂ, feasible moment ∧ objective moment = value }
  let exactValue : ℕ → ℝ := fun n => ((n : ℝ) + 3) * ((n : ℝ) - 1) / 8
  ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 3 ≤ threshold ∧
    ∀ n : ℕ, threshold ≤ n → Odd n →
      ∃ level : ℕ,
        IsLeast { k : ℕ | 1 ≤ k ∧ relaxationValue n k = exactValue n } level ∧
          c * (n : ℝ) ≤ (level : ℝ)
