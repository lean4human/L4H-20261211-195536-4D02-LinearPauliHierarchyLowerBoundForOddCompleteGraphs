import AxisExactUpper
import OddPairAction

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

theorem axisSquare_matrixMoment {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (gate : Letter n → Matrix V V ℂ) (hermitian : ∀ a, (gate a)ᴴ = gate a)
    (ψ : V → ℂ) (a : Fin 3) :
    axisSquare (matrixMoment gate ψ) a =
      (vectorPairing (∑ i : Fin n, gate (i, a) *ᵥ ψ) (∑ i : Fin n, gate (i, a) *ᵥ ψ)).re := by
  let u (i : Fin n) := gate (i, a) *ᵥ ψ
  have hentry (i j : Fin n) : matrixMoment gate ψ [(i, a), (j, a)] = vectorPairing (u i) (u j) := by
    simp only [matrixMoment, matrixWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← Matrix.mulVec_mulVec]
    have h := vectorPairing_adjoint (gate (i, a)) ψ (u j)
    rw [hermitian] at h
    exact h
  have hsum : vectorPairing (∑ i, u i) (∑ i, u i) = ∑ i, ∑ j, vectorPairing (u i) (u j) := by
    have hu : (fun x => ∑ i, u i x) = ∑ i, u i := by
      funext x
      rw [Finset.sum_apply]
    have hleft : vectorPairing (∑ i, u i) (∑ i, u i) =
        ∑ i, vectorPairing (u i) (∑ j, u j) := by
      simpa only [one_mul, star_one, hu] using
        vectorPairing_sum_left u (∑ i, u i) (fun _ => 1)
    have hright (i : Fin n) : vectorPairing (u i) (∑ j, u j) = ∑ j, vectorPairing (u i) (u j) := by
      simpa only [one_mul, mul_one, hu] using vectorPairing_sum_right (u i) u (fun _ => 1)
    exact hleft.trans (Finset.sum_congr rfl fun i _ => hright i)
  change axisSquare (matrixMoment gate ψ) a = (vectorPairing (∑ i, u i) (∑ i, u i)).re
  simp only [axisSquare, hentry, hsum, Complex.re_sum]

def reindexedOddGate (m : ℕ) (l : Letter (2 * m + 1)) : Matrix (OddPairedBasis m) (OddPairedBasis m) ℂ :=
  oddGate ((oddSitesEquiv m).symm l.1) l.2

theorem odd_product_attains (m level : ℕ) : ∃ moment : Word (2 * m + 1) → ℂ,
    Feasible level moment ∧ objective moment = exactValue (2 * m + 1) := by
  let gate := reindexedOddGate m
  let ψ := singletProduct m
  have hHerm (l : Letter (2 * m + 1)) : (gate l)ᴴ = gate l := oddGate_adjoint _ _
  have hsq (l : Letter (2 * m + 1)) : gate l * gate l = 1 := oddGate_square _ _
  have hanti (i : Fin (2 * m + 1)) (a b : Fin 3) (hne : a ≠ b) :
      gate (i,a) * gate (i,b) = -(gate (i,b) * gate (i,a)) := oddGate_anticomm _ hne
  have hcomm (i j : Fin (2 * m + 1)) (a b : Fin 3) (hne : i ≠ j) :
      gate (i,a) * gate (j,b) = gate (j,b) * gate (i,a) :=
    oddGate_commute ((oddSitesEquiv m).symm.injective.ne hne) a b
  have hf (k : ℕ) := matrixMoment_feasible gate ψ (singletProduct_normalized m) hHerm hsq hanti hcomm k
  refine ⟨matrixMoment gate ψ, hf level, objective_eq_exact_of_axis_eq (le_refl 1) (hf 1) ?_⟩
  intro a
  rw [axisSquare_matrixMoment gate hHerm]
  have hsum : (∑ i : Fin (2 * m + 1), gate (i, a) *ᵥ ψ) = oddGate (.inr 0) a *ᵥ ψ := by
    change (∑ i, oddGate ((oddSitesEquiv m).symm i) a *ᵥ ψ) = _
    rw [(oddSitesEquiv m).symm.sum_comp (fun s => oddGate s a *ᵥ ψ), oddGate_total]
  rw [hsum, ← vectorPairing_adjoint, oddGate_adjoint, Matrix.mulVec_mulVec, oddGate_square,
    Matrix.one_mulVec, singletProduct_normalized]
  rfl

theorem relaxationValue_odd_at_n {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    relaxationValue n n = exactValue n := by
  obtain ⟨m, hm⟩ := hodd
  have hsize : n = 2 * m + 1 := by omega
  have hattain : ∃ moment : Word n → ℂ, Feasible n moment ∧ objective moment = exactValue n := by
    rw [hsize]
    exact odd_product_attains m (2 * m + 1)
  unfold relaxationValue
  have hbound : ∀ x ∈ {value : ℝ | ∃ moment : Word n → ℂ, Feasible n moment ∧ objective moment = value},
      x ≤ exactValue n := by
    rintro x ⟨moment, hf, rfl⟩
    exact objective_level_n_le_exact hn ⟨m, hm⟩ hf
  exact le_antisymm (csSup_le ⟨_, hattain⟩ hbound) (le_csSup ⟨_, hbound⟩ hattain)

end PauliHierarchy
