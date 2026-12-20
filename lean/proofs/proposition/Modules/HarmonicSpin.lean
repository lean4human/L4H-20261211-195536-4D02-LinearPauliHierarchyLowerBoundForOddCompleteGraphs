import SpinNullSpace

open scoped BigOperators Matrix

namespace PauliHierarchy

theorem stringSupport_update {n : ℕ} (p : PauliString n) (i : Fin n) (b : Fin 4) :
    stringSupport (Function.update p i b) =
      if b = 0 then (stringSupport p).erase i else insert i (stringSupport p) := by
  ext j
  by_cases hji : j = i
  · subst j
    by_cases hb : b = 0 <;> simp [stringSupport, hb]
  · by_cases hb : b = 0 <;> simp [stringSupport, hb, hji, Function.update_of_ne]

theorem support_unchanged_or_shrinks {n : ℕ} (p : PauliString n) (i : Fin n)
    (b : Fin 4) (hi : p i ≠ 0) :
    (stringSupport (Function.update p i b)).card ≤ (stringSupport p).card := by
  rw [stringSupport_update]
  by_cases hb : b = 0
  · simpa [hb] using (Finset.card_erase_le : ((stringSupport p).erase i).card ≤ (stringSupport p).card)
  · have hm : i ∈ stringSupport p := by simpa [stringSupport] using hi
    simp [hb, Finset.insert_eq_of_mem hm]

theorem support_add_site {n : ℕ} (p : PauliString n) (i : Fin n) (a : Fin 3)
    (hi : p i = 0) :
    (stringSupport (Function.update p i a.succ)).card = (stringSupport p).card + 1 := by
  have hm : i ∉ stringSupport p := by simp [stringSupport, hi]
  simp [stringSupport_update, Fin.succ_ne_zero, Finset.card_insert_of_notMem hm]

theorem pauliStringMatrix_update_nonzero {n : ℕ} (p : PauliString n) (i : Fin n)
    (a : Fin 3) (hi : p i = 0) :
    pauliStringMatrix (Function.update p i a.succ) =
      pauliStringMatrix p * pauliGate (i, a) := by
  rw [pauliString_rightLetter, hi, digitProduct_left_zero]
  simp [digitPhase]

theorem string_mem_wordSpan {n d : ℕ} (p : PauliString n) (hd : (stringSupport p).card ≤ d) :
    pauliStringMatrix p ∈ wordSpan n d := by
  classical
  induction hcard : (stringSupport p).card using Nat.strong_induction_on generalizing p d with
  | h c ih =>
    by_cases hc : c = 0
    · have hz : p = fun _ => 0 := by
        funext i
        by_contra hne
        have hm : i ∈ stringSupport p := by simpa [stringSupport] using hne
        exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hm⟩)) (hcard.trans hc)
      subst p
      apply Submodule.subset_span
      exact ⟨[], by simp, by simp [matrixWord, pauliStringMatrix, digitPauli_zero, slotProduct_one]⟩
    · have hpos : 0 < (stringSupport p).card := by omega
      obtain ⟨i, hm⟩ := Finset.card_pos.mp hpos
      have hi : p i ≠ 0 := by simpa [stringSupport] using hm
      obtain ⟨a, ha⟩ : ∃ a : Fin 3, a.succ = p i := by
        refine ⟨(p i).pred hi, ?_⟩
        exact Fin.succ_pred _ _
      let q := Function.update p i 0
      have hqz : q i = 0 := by simp [q]
      have hrestore : Function.update q i a.succ = p := by
        ext j
        by_cases he : j = i
        · subst j
          rw [Function.update_self, ha]
        · simp [q, Function.update_of_ne he]
      have hq : (stringSupport q).card + 1 = c := by
        rw [← support_add_site q i a hqz, hrestore, hcard]
      have hshort : (stringSupport q).card ≤ d - 1 := by omega
      have hleft := ih _ (by omega) q hshort rfl
      have hright : pauliGate (i, a) ∈ wordSpan n 1 := by
        apply Submodule.subset_span
        exact ⟨[(i, a)], by simp, by simp [matrixWord]⟩
      have hmul := wordSpan_mul hleft hright
      rw [← pauliStringMatrix_update_nonzero q i a hqz, hrestore,
        show d - 1 + 1 = d by omega] at hmul
      exact hmul

theorem harmonic_insertion_sum {n d k : ℕ} (p : PauliString n)
    (hp : (stringSupport p).card ≤ d) (a : Fin 3) (hk : k + d < n)
    {A : PauliOperator n} (hA : A ∈ wordSpan n k) :
    densityFunctional (pairingDensity n)
      (Aᴴ * (∑ i ∈ Finset.univ.filter (fun i => p i = 0),
        pauliStringMatrix (Function.update p i a.succ))) =
      -densityFunctional (pairingDensity n)
        (Aᴴ * (∑ i ∈ Finset.univ.filter (fun i => p i ≠ 0),
          pauliStringMatrix p * pauliGate (i, a))) := by
  have hz := pairingDensity_spin_orthogonal hk hA (string_mem_wordSpan p hp) a
  unfold spinForm at hz
  rw [show pauliStringMatrix p * (∑ i, pauliGate (i, a)) =
    ∑ i, pauliStringMatrix p * pauliGate (i, a) from Finset.mul_sum ..] at hz
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i = 0)
    (fun i => pauliStringMatrix p * pauliGate (i, a)), mul_add, map_add] at hz
  have htop : (∑ i ∈ Finset.univ.filter (fun i => p i = 0),
      pauliStringMatrix (Function.update p i a.succ)) =
      ∑ i ∈ Finset.univ.filter (fun i => p i = 0), pauliStringMatrix p * pauliGate (i, a) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact pauliStringMatrix_update_nonzero p i a (Finset.mem_filter.mp hi).2
  rw [htop]
  exact eq_neg_iff_add_eq_zero.mpr hz

end PauliHierarchy
