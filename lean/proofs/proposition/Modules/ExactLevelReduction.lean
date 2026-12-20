import PauliModel

namespace PauliHierarchy

theorem frozen_of_exact_at_n_and_large_values
    (exact_at_n : ∀ n : ℕ, 3 ≤ n → Odd n → relaxationValue n n = exactValue n)
    (large_values : ∀ n k : ℕ, 3 ≤ n → Odd n → 1 ≤ k → 4 * k ≤ n + 1 →
      relaxationValue n k = (n : ℝ) * ((n : ℝ) + 2) / 8) : LinearLevelBound := by
  unfold LinearLevelBound
  refine ⟨1 / 4, by norm_num, 3, le_rfl, ?_⟩
  intro n hn hodd
  let p (k : ℕ) : Prop := 1 ≤ k ∧ relaxationValue n k = exactValue n
  classical
  have hp : ∃ k, p k := ⟨n, by omega, exact_at_n n hn hodd⟩
  have hmin := Nat.find_spec hp
  have hleast : IsLeast {k : ℕ | 1 ≤ k ∧ relaxationValue n k = exactValue n} (Nat.find hp) :=
    ⟨hmin, fun _ hk => Nat.find_min' hp hk⟩
  refine ⟨Nat.find hp, hleast, ?_⟩
  by_contra! hlt
  have hltR : 4 * (Nat.find hp : ℝ) < n := by linarith
  have hltN : 4 * Nat.find hp < n := by exact_mod_cast hltR
  have hlarge := large_values n (Nat.find hp) hn hodd hmin.1 (by omega)
  have heq := hmin.2
  rw [hlarge] at heq
  dsimp [exactValue] at heq
  ring_nf at heq
  linarith

end PauliHierarchy
