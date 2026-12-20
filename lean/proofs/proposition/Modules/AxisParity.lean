import PauliModel

open scoped BigOperators

namespace PauliHierarchy

def axisWord {n : ℕ} (a : Fin 3) (sites : List (Fin n)) : Word n :=
  sites.map fun i => (i, a)

theorem axis_moment_perm {n level : ℕ} {moment : Word n → ℂ}
    (feasible : Feasible level moment) (a : Fin 3) {s t : List (Fin n)} (perm : s.Perm t)
    (pre post : List (Fin n)) (hlen : (pre ++ s ++ post).length ≤ 2 * level) :
    moment (axisWord a (pre ++ s ++ post)) = moment (axisWord a (pre ++ t ++ post)) := by
  induction perm generalizing pre post with
  | nil => rfl
  | cons i p ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [i]) post (by
        simpa only [List.length_append, List.length_singleton, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen)
  | swap i j rest =>
    by_cases hij : j = i
    · subst j
      rfl
    · have h := feasible.2.2.2.2.2 (axisWord a pre) (axisWord a (rest ++ post))
        (by simpa [axisWord, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen)
        j i a a hij
      simpa [axisWord, List.append_assoc] using h
  | trans p q ihp ihq =>
    exact (ihp pre post hlen).trans (ihq pre post (by simpa only [List.length_append,
      ← p.length_eq] using hlen))

theorem axis_moment_cancel {n level : ℕ} {moment : Word n → ℂ}
    (feasible : Feasible level moment) (a : Fin 3) (i : Fin n) (pre post : List (Fin n))
    (hlen : pre.length + 2 + post.length ≤ 2 * level) :
    moment (axisWord a (pre ++ [i, i] ++ post)) = moment (axisWord a (pre ++ post)) := by
  simpa [axisWord] using feasible.2.2.2.1 (axisWord a pre) (axisWord a post)
    (by simpa [axisWord] using hlen) (i, a)

def signedAxis (b : Bool) : ℤ := if b then 1 else -1

theorem signedAxis_odd_sum_sq {n : ℕ} (hn : Odd n) (s : Fin n → Bool) :
    1 ≤ (∑ i, signedAxis (s i)) ^ 2 := by
  have hterm (i : Fin n) : signedAxis (s i) = 2 * (if s i then (1 : ℤ) else 0) - 1 := by
    cases s i <;> norm_num [signedAxis]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  set votes : ℤ := ∑ i : Fin n, if s i then 1 else 0
  obtain ⟨half, hh⟩ := hn
  have hnZ : (n : ℤ) = 2 * (half : ℤ) + 1 := by exact_mod_cast hh
  have hne : 2 * votes - (n : ℤ) ≠ 0 := by omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hb : 2 * votes - (n : ℤ) ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -(2 * votes - (n : ℤ)) - 1 by omega)
      (show 0 ≤ -(2 * votes - (n : ℤ)) + 1 by omega)]
  · have hb : 1 ≤ 2 * votes - (n : ℤ) := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2 * votes - (n : ℤ) - 1 by omega)
      (show 0 ≤ 2 * votes - (n : ℤ) + 1 by omega)]

end PauliHierarchy
