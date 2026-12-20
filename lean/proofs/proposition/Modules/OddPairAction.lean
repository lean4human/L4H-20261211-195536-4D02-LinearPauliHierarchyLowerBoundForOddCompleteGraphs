import OddPairState

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

theorem oddGate_action {m : ℕ} (s : OddSites m) (a : Fin 3) :
    oddGate s a *ᵥ singletProduct m = slotVector (fun b =>
      if b = oddSiteBlock s then pairGate (oddSiteSide s) a *ᵥ blockState b else blockState b) := by
  rw [oddGate, singletProduct, slotProduct_mulVec]
  congr 1
  funext b
  by_cases hb : b = oddSiteBlock s <;> simp [oddGateSlot, hb]

theorem oddGate_pair_cancels {m : ℕ} (r : Fin m) (a : Fin 3) :
    oddGate (.inl (r, 0)) a *ᵥ singletProduct m +
      oddGate (.inl (r, 1)) a *ᵥ singletProduct m = 0 := by
  rw [oddGate_action, oddGate_action]
  funext x
  let b : OddBlocks m := .inl r
  let changed (side : Fin 2) (j : OddBlocks m) : ℂ :=
    if j = b then (pairGate side a *ᵥ blockState j) (x j) else blockState j (x j)
  have hchange (side : Fin 2) (j : OddBlocks m) :
      (if j = b then pairGate side a *ᵥ blockState j else blockState j) (x j) = changed side j := by
    by_cases hj : j = b <;> simp [changed, hj]
  simp only [Pi.add_apply, Pi.zero_apply, slotVector, oddSiteBlock, oddSiteSide, ← show b = .inl r from rfl,
    hchange]
  change (∏ j, changed 0 j) + (∏ j, changed 1 j) = 0
  rw [← Finset.mul_prod_erase Finset.univ (changed 0) (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ (changed 1) (Finset.mem_univ b)]
  have hprod (side : Fin 2) : (∏ j ∈ Finset.univ.erase b, changed side j) =
      ∏ j ∈ Finset.univ.erase b, blockState j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [changed, (Finset.mem_erase.mp hj).1]
  rw [hprod 0, hprod 1, ← add_mul]
  have hz : changed 0 b + changed 1 b = 0 := by
    have hh := congrFun (pairPauli_singlet_zero a) (x b)
    rw [Matrix.add_mulVec] at hh
    simpa [changed, b, pairGate, blockState] using hh
  rw [hz, zero_mul]

theorem oddGate_total {m : ℕ} (a : Fin 3) :
    (∑ s : OddSites m, oddGate s a *ᵥ singletProduct m) =
      oddGate (.inr 0) a *ᵥ singletProduct m := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, oddGate_pair_cancels, Finset.sum_const_zero, zero_add]

end PauliHierarchy
