import HarmonicDegree

open scoped BigOperators Matrix

namespace PauliHierarchy

theorem pauliCoefficientSum_add {n : ℕ} (c₁ c₂ : PauliString n → ℂ) :
    pauliCoefficientSum (c₁ + c₂) = pauliCoefficientSum c₁ + pauliCoefficientSum c₂ := by
  simp [pauliCoefficientSum, add_smul, Finset.sum_add_distrib]

theorem pauliCoefficientSum_smul {n : ℕ} (a : ℂ) (c : PauliString n → ℂ) :
    pauliCoefficientSum (a • c) = a • pauliCoefficientSum c := by
  simp [pauliCoefficientSum, smul_smul, Finset.smul_sum]

theorem wordSpan_coefficients {n d : ℕ} {A : PauliOperator n} (hA : A ∈ wordSpan n d) :
    ∃ c : PauliString n → ℂ, (∀ p, d < (stringSupport p).card → c p = 0) ∧
      A = pauliCoefficientSum c := by
  classical
  induction hA using Submodule.span_induction with
  | mem B h =>
    obtain ⟨w, hw, rfl⟩ := h
    let p := (reducePauliWord w).2
    let u := Complex.I ^ (reducePauliWord w).1
    refine ⟨Pi.single p u, ?_, ?_⟩
    · intro q hq
      have hne : q ≠ p := by
        intro h
        subst q
        exact (not_lt_of_ge ((reduced_word_support w).trans hw)) hq
      simp [Pi.single_apply, hne]
    · rw [reduced_word_matrix]
      simp [pauliCoefficientSum, p, u, Pi.single_apply, ite_smul]
  | zero => exact ⟨(fun _ => (0 : ℂ)), fun _ _ => rfl, by simp [pauliCoefficientSum]⟩
  | add A B _ _ hA hB =>
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨b, hb, rfl⟩ := hB
    exact ⟨a + b, fun p hp => by simp [ha p hp, hb p hp], (pauliCoefficientSum_add a b).symm⟩
  | smul u A _ hA =>
    obtain ⟨a, ha, rfl⟩ := hA
    exact ⟨u • a, fun p hp => by simp [ha p hp], (pauliCoefficientSum_smul u a).symm⟩

theorem wordSpan_monotone {n d k : ℕ} (h : d ≤ k) : wordSpan n d ≤ wordSpan n k := by
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

theorem wordSpan_harmonic_decomposition {n d k : ℕ} (hd : d ≤ k) (hn : k + d ≤ n)
    {A : PauliOperator n} (hA : A ∈ wordSpan n d) :
    ∃ c : Fin (d + 1) → PauliString n → ℂ,
      (∀ e, HarmonicCoefficients e.val (c e)) ∧
      ∀ B ∈ wordSpan n k, densityFunctional (pairingDensity n) (Bᴴ * A) =
        densityFunctional (pairingDensity n) (Bᴴ * ∑ e, pauliCoefficientSum (c e)) := by
  classical
  induction d generalizing A with
  | zero =>
    obtain ⟨x, hx, rfl⟩ := wordSpan_coefficients hA
    refine ⟨fun _ => x, ?_, ?_⟩
    · intro e
      have he : e.val = 0 := Fin.eq_zero e ▸ rfl
      exact ⟨fun p hp => hx p (by omega), fun p a hp => by omega⟩
    · simp
  | succ d ih =>
    obtain ⟨x, hx, rfl⟩ := wordSpan_coefficients hA
    let top (p : PauliString n) := if (stringSupport p).card = d + 1 then x p else 0
    let rest (p : PauliString n) := if (stringSupport p).card ≤ d then x p else 0
    have hxsum : x = top + rest := by
      funext p
      by_cases htop : (stringSupport p).card = d + 1
      · simp [top, rest, htop]
      · by_cases hrest : (stringSupport p).card ≤ d
        · simp [top, rest, htop, hrest]
        · have hlarge : d + 1 < (stringSupport p).card := by omega
          simp [top, rest, htop, hrest, hx p hlarge]
    obtain ⟨y, R, hy, hR, hpair⟩ :=
      project_highest_coefficients (n := n) (d := d) (k := k) (by omega) top
        (fun p hp => by simp [top, hp])
    have hrest : pauliCoefficientSum rest ∈ wordSpan n d :=
      sum_degree_mem_wordSpan rest (fun p hp => by simp [rest, Nat.not_le_of_gt hp])
    obtain ⟨c, hc, hrec⟩ := ih (by omega) (by omega) ((wordSpan n d).add_mem hR hrest)
    refine ⟨Fin.snoc c y, ?_, ?_⟩
    · intro e
      refine Fin.lastCases ?_ (fun j => ?_) e
      · simpa using hy
      · simpa using hc j
    · intro B hB
      conv_lhs => rw [hxsum, pauliCoefficientSum_add, mul_add, map_add, hpair B hB, mul_add, map_add]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_add, map_add]
      have hh := hrec B hB
      simp only [mul_add, map_add] at hh
      rw [add_assoc, hh, add_comm]

end PauliHierarchy
