import PairingDensity
import LowMomentReduction

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace PauliHierarchy

def PairingPositive (n k : ℕ) : Prop :=
  ∀ (size : ℕ) (words : Fin size → Word n), (∀ i, (words i).length ≤ k) →
    ∀ coefficients : Fin size → ℂ,
      let A := ∑ i, coefficients i • matrixWord pauliGate (words i)
      0 ≤ (densityFunctional (pairingDensity n) (Aᴴ * A)).re

theorem frozen_of_pairing_positive
    (positive : ∀ n k : ℕ, 3 ≤ n → Odd n → 1 ≤ k → 4 * k ≤ n + 1 → PairingPositive n k) :
    LinearLevelBound := by
  apply frozen_of_low_moment
  intro n k hn hodd hk hwindow
  let L := densityFunctional (pairingDensity n)
  refine ⟨fun word => L (matrixWord pauliGate word), ?_, ?_⟩
  · exact feasible_of_matrix_functional L (pairingDensity_unit n)
      (densityFunctional_star _ (pairingDensity_adjoint n)) (positive n k hn hodd hk hwindow)
  · intro i j a hne
    exact pairingDensity_two_sites i j hne a

def PairingStringsPositive (n k : ℕ) : Prop :=
  ∀ (size : ℕ) (strings : Fin size → PauliString n),
    (∀ i, (stringSupport (strings i)).card ≤ k) → ∀ coefficients : Fin size → ℂ,
      let A := ∑ i, coefficients i • pauliStringMatrix (strings i)
      0 ≤ (densityFunctional (pairingDensity n) (Aᴴ * A)).re

theorem pairing_positive_of_strings {n k : ℕ} (positive : PairingStringsPositive n k) :
    PairingPositive n k := by
  intro size words hshort coefficients
  let strings (i : Fin size) := (reducePauliWord (words i)).2
  let weights (i : Fin size) := coefficients i * Complex.I ^ (reducePauliWord (words i)).1
  have hsupport (i : Fin size) : (stringSupport (strings i)).card ≤ k :=
    (reduced_word_support (words i)).trans (hshort i)
  have hsum : (∑ i, coefficients i • matrixWord pauliGate (words i)) =
      ∑ i, weights i • pauliStringMatrix (strings i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [reduced_word_matrix, smul_smul]
  dsimp only
  rw [hsum]
  exact positive size strings hsupport weights

abbrev ShortPauliStrings (n k : ℕ) := {p : PauliString n // (stringSupport p).card ≤ k}

noncomputable def pairingGram (n k : ℕ) : Matrix (ShortPauliStrings n k) (ShortPauliStrings n k) ℂ :=
  fun p q => Complex.I ^ (∑ i, digitPhase (p.val i) (q.val i)) *
    pairingWeight (fun i => digitProduct (p.val i) (q.val i))

theorem density_pairingGram {n k : ℕ} (p q : ShortPauliStrings n k) :
    densityFunctional (pairingDensity n) (pauliStringMatrix p.val * pauliStringMatrix q.val) =
      pairingGram n k p q := by
  rw [pauliStringMatrix_mul, map_smul, pairingDensity_expectation]
  rfl

theorem pairingGram_hermitian (n k : ℕ) : (pairingGram n k).IsHermitian := by
  change (pairingGram n k)ᴴ = pairingGram n k
  ext p q : 1
  change star (pairingGram n k q p) = pairingGram n k p q
  rw [← density_pairingGram q p, ← density_pairingGram p q,
    ← densityFunctional_star _ (pairingDensity_adjoint n), Matrix.conjTranspose_mul,
    pauliStringMatrix_adjoint, pauliStringMatrix_adjoint]

theorem pairingGram_psd_of_re_nonnegative {n k : ℕ}
    (h : ∀ c : ShortPauliStrings n k → ℂ,
      0 ≤ (star c ⬝ᵥ (pairingGram n k *ᵥ c)).re) : (pairingGram n k).PosSemidef := by
  classical
  have hHerm := pairingGram_hermitian n k
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro c
  have hreal := hHerm.star_dotProduct_mulVec_comm c c
  have him := congrArg Complex.im hreal
  change -(star c ⬝ᵥ (pairingGram n k *ᵥ c)).im = _ at him
  exact Complex.nonneg_iff.mpr ⟨h c, by linarith⟩

theorem frozen_of_pairingGram_psd
    (positive : ∀ n k : ℕ, 3 ≤ n → Odd n → 1 ≤ k → 4 * k ≤ n + 1 →
      (pairingGram n k).PosSemidef) : LinearLevelBound := by
  apply frozen_of_pairing_positive
  intro n k hn ho hk hw
  apply pairing_positive_of_strings
  intro size strings hs c
  let s (i : Fin size) : ShortPauliStrings n k := ⟨strings i, hs i⟩
  let A (i : Fin size) := pauliStringMatrix (strings i)
  let L := densityFunctional (pairingDensity n)
  have hgram : ((pairingGram n k).submatrix s s).PosSemidef := (positive n k hn ho hk hw).submatrix s
  have hq := hgram.dotProduct_mulVec_nonneg c
  have hre := (Complex.nonneg_iff.mp hq).1
  change 0 ≤ (L ((∑ i, c i • A i)ᴴ * ∑ i, c i • A i)).re
  have hentry (i j : Fin size) : L (A i * A j) = pairingGram n k (s i) (s j) :=
    density_pairingGram (s i) (s j)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, show ∀ i, (A i)ᴴ = A i from
    fun i => pauliStringMatrix_adjoint (strings i), Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, Matrix.smul_mul, Matrix.mul_smul, map_smul, smul_eq_mul, hentry]
  simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Finset.mul_sum,
    mul_assoc, mul_comm (c _)] using hre

end PauliHierarchy
