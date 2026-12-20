import HarmonicProjection
import HarmonicSpin

open scoped BigOperators Matrix

namespace PauliHierarchy

noncomputable def pauliCoefficientSum {n : ℕ} (c : PauliString n → ℂ) : PauliOperator n :=
  ∑ p, c p • pauliStringMatrix p

def unusedSites {n : ℕ} (d : ℕ) (p : PauliString n) : Finset (Fin n) :=
  if (stringSupport p).card = d then Finset.univ.filter (fun i => p i = 0) else ∅

def insertAxis {n : ℕ} (column : PauliString n × Fin 3) (i : Fin n) : PauliString n :=
  Function.update column.1 i column.2.succ

def HarmonicCoefficients {n : ℕ} (d : ℕ) (c : PauliString n → ℂ) : Prop :=
  (∀ p, (stringSupport p).card ≠ d → c p = 0) ∧
  ∀ p a, (stringSupport p).card + 1 = d →
    ∑ i ∈ Finset.univ.filter (fun i => p i = 0), c (insertAxis (p, a) i) = 0

theorem sum_degree_mem_wordSpan {n d : ℕ} (c : PauliString n → ℂ)
    (hc : ∀ p, d < (stringSupport p).card → c p = 0) :
    pauliCoefficientSum c ∈ wordSpan n d := by
  apply Submodule.sum_mem
  intro p _
  by_cases hp : (stringSupport p).card ≤ d
  · exact (wordSpan n d).smul_mem _ (string_mem_wordSpan _ hp)
  · simp [hc _ (Nat.lt_of_not_ge hp)]

theorem usedSite_terms_mem_wordSpan {n d : ℕ} (p : PauliString n)
    (hp : (stringSupport p).card ≤ d) (a : Fin 3) :
    (∑ i ∈ Finset.univ.filter (fun i => p i ≠ 0),
      pauliStringMatrix p * pauliGate (i, a)) ∈ wordSpan n d := by
  apply Submodule.sum_mem
  intro i hi
  rw [pauliString_rightLetter]
  apply Submodule.smul_mem
  exact string_mem_wordSpan _ ((support_unchanged_or_shrinks _ _ _ (Finset.mem_filter.mp hi).2).trans hp)

theorem project_highest_coefficients {n d k : ℕ} (hk : k + d < n)
    (x : PauliString n → ℂ)
    (hx : ∀ p, (stringSupport p).card ≠ d + 1 → x p = 0) :
    ∃ y : PauliString n → ℂ, ∃ R : PauliOperator n,
      HarmonicCoefficients (d + 1) y ∧ R ∈ wordSpan n d ∧
      ∀ A ∈ wordSpan n k, densityFunctional (pairingDensity n) (Aᴴ * pauliCoefficientSum x) =
        densityFunctional (pairingDensity n) (Aᴴ * (pauliCoefficientSum y + R)) := by
  classical
  let sites (j : PauliString n × Fin 3) := unusedSites d j.1
  obtain ⟨y, c, hxy, hy⟩ := incidence_projection sites insertAxis x
  let R := -(∑ j : PauliString n × Fin 3, c j •
    if (stringSupport j.1).card = d then
      ∑ i ∈ Finset.univ.filter (fun i => j.1 i ≠ 0),
        pauliStringMatrix j.1 * pauliGate (i, j.2)
    else 0)
  refine ⟨y, R, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    have hrow (j : PauliString n × Fin 3) : incidenceColumns sites insertAxis p j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hj : (stringSupport j.1).card = d
      · have hi0 : j.1 i = 0 := by simpa [sites, unusedSites, hj] using hi
        have hne : p ≠ insertAxis j i := by
          intro h
          rw [h] at hp
          exact hp ((support_add_site j.1 i j.2 hi0).trans (congrArg (· + 1) hj))
        simp [hne]
      · simp [sites, unusedSites, hj] at hi
    have hp' := congrFun hxy p
    simpa [hx _ hp, Matrix.mulVec, dotProduct, hrow] using hp'.symm
  · intro p a hp
    have hpd : (stringSupport p).card = d := by omega
    simpa [sites, unusedSites, hpd] using hy (p, a)
  · dsimp only [R]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    split
    · rename_i hj
      exact usedSite_terms_mem_wordSpan j.1 hj.le j.2
    · exact Submodule.zero_mem _
  · intro A hA
    rw [hxy]
    have hsum : pauliCoefficientSum (y + incidenceColumns sites insertAxis *ᵥ c) =
        pauliCoefficientSum y + ∑ j, c j • ∑ i ∈ sites j,
          pauliStringMatrix (insertAxis j i) := by
      unfold pauliCoefficientSum
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [sum_incidenceColumns_mulVec]
    rw [hsum, mul_add, map_add, mul_add, map_add]
    congr 1
    dsimp only [R]
    simp only [mul_neg, map_neg, Finset.mul_sum, map_sum, Matrix.mul_smul, map_smul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (stringSupport j.1).card = d
    · simp only [sites, unusedSites, hj, ite_true, insertAxis]
      rw [← map_sum, ← Finset.mul_sum, harmonic_insertion_sum j.1 hj.le j.2 hk hA, smul_neg]
    · simp [sites, unusedSites, hj]

end PauliHierarchy
