import PairSinglet

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

abbrev OddSites (m : ℕ) := (Fin m × Fin 2) ⊕ Fin 1
abbrev OddBlocks (m : ℕ) := Fin m ⊕ Fin 1
abbrev OddPairedBasis (m : ℕ) := OddBlocks m → QubitPair

def oddSiteBlock {m : ℕ} : OddSites m → OddBlocks m
  | .inl i => .inl i.1
  | .inr i => .inr i

def oddSiteSide {m : ℕ} : OddSites m → Fin 2
  | .inl i => i.2
  | .inr _ => 0

theorem oddSite_injective (m : ℕ) :
    Function.Injective (fun s : OddSites m => (oddSiteBlock s, oddSiteSide s)) := by
  rintro (x | x) (y | y) h <;> simp [oddSiteBlock, oddSiteSide, Prod.ext_iff] at h ⊢
  · exact h
  · exact h

def oddSitesEquiv (m : ℕ) : OddSites m ≃ Fin (2 * m + 1) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

def residualPair (x : QubitPair) : ℂ := if x = (0, 0) then 1 else 0

noncomputable def blockState {m : ℕ} : OddBlocks m → QubitPair → ℂ
  | .inl _ => singlet
  | .inr _ => residualPair

noncomputable def singletProduct (m : ℕ) : OddPairedBasis m → ℂ :=
  slotVector blockState

theorem residualPair_normalized : vectorPairing residualPair residualPair = 1 := by
  simp [vectorPairing, residualPair]

theorem singletProduct_normalized (m : ℕ) : vectorPairing (singletProduct m) (singletProduct m) = 1 := by
  unfold vectorPairing singletProduct slotVector
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (b : OddBlocks m) y => star (blockState b y) * blockState b y)]
  change (∏ b : OddBlocks m, vectorPairing (blockState b) (blockState b)) = 1
  apply Finset.prod_eq_one
  intro b _
  cases b <;> simp [blockState, singlet_normalized, residualPair_normalized]

def oddGateSlot {m : ℕ} (s : OddSites m) (a : Fin 3) (b : OddBlocks m) :
    Matrix QubitPair QubitPair ℂ :=
  if b = oddSiteBlock s then pairGate (oddSiteSide s) a else 1

def oddGate {m : ℕ} (s : OddSites m) (a : Fin 3) : Matrix (OddPairedBasis m) (OddPairedBasis m) ℂ :=
  slotProduct (oddGateSlot s a)

theorem oddGate_adjoint {m : ℕ} (s : OddSites m) (a : Fin 3) : (oddGate s a)ᴴ = oddGate s a := by
  rw [oddGate, slotProduct_adjoint]
  congr 1
  funext b
  by_cases hb : b = oddSiteBlock s <;> simp [oddGateSlot, hb, pairGate_adjoint]

theorem oddGate_square {m : ℕ} (s : OddSites m) (a : Fin 3) : oddGate s a * oddGate s a = 1 := by
  simp only [oddGate, slotProduct_mul, ← slotProduct_one (ι := OddBlocks m) (Q := QubitPair)]
  congr 1
  funext b
  by_cases hb : b = oddSiteBlock s <;> simp [oddGateSlot, hb, pairGate_square]

theorem oddGate_anticomm {m : ℕ} (s : OddSites m) {a b : Fin 3} (hne : a ≠ b) :
    oddGate s a * oddGate s b = -(oddGate s b * oddGate s a) := by
  simp only [oddGate, slotProduct_mul, ← slotProduct_neg_slot _ (oddSiteBlock s)]
  congr 1
  funext c
  by_cases hc : c = oddSiteBlock s <;> simp [oddGateSlot, hc, pairGate_anticomm _ hne]

theorem oddGate_commute {m : ℕ} {s t : OddSites m} (hne : s ≠ t) (a b : Fin 3) :
    oddGate s a * oddGate t b = oddGate t b * oddGate s a := by
  simp only [oddGate, slotProduct_mul]
  congr 1
  funext c
  by_cases hs : c = oddSiteBlock s <;> by_cases ht : c = oddSiteBlock t
  · have hr : oddSiteSide s ≠ oddSiteSide t := by
      intro heq
      exact hne (oddSite_injective m (Prod.ext (hs.symm.trans ht) heq))
    simp only [oddGateSlot, if_pos hs, if_pos ht]
    exact pairGate_commute hr a b
  · simp only [oddGateSlot, if_pos hs, if_neg ht, mul_one, one_mul]
  · simp only [oddGateSlot, if_neg hs, if_pos ht, one_mul, mul_one]
  · simp only [oddGateSlot, if_neg hs, if_neg ht]

end PauliHierarchy
