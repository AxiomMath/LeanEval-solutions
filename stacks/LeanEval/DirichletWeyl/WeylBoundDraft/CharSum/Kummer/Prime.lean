module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.AdicPrime
public import Mathlib.NumberTheory.DirichletCharacter.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Node K0: the auxiliary prime `ℓ ≡ 1 mod (p - 1)` and transported Dirichlet characters

(BLUEPRINT-CS.md, node K0.) The heavy lifting (Hensel, the embedding `ℚ_[ℓ] →+* ℂ`, the lift of
`ℂ`-valued characters) lives in `WeylBoundDraft.CharSum.AdicPrime`; here we collect the statements
in the form requested by the blueprint.
-/

@[expose] public section

open Polynomial

namespace DirichletWeylBound.CharSum

/-- For every `p` and `n` there is a prime `ℓ > p` with `ℓ ≡ 1 [MOD n]` (`n ≠ 0`). -/
theorem exists_prime_gt_modEq_one' (p n : ℕ) (hn : n ≠ 0) :
    ∃ ℓ, ℓ.Prime ∧ ℓ ≡ 1 [MOD n] ∧ p < ℓ := by
  obtain ⟨ℓ, h1, h2, h3⟩ := Nat.exists_prime_gt_modEq_one p hn
  exact ⟨ℓ, h1, h3, h2⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- For `n ∣ ℓ - 1`, the polynomial `X ^ n - 1` splits over `ℚ_[ℓ]` with `n` distinct roots. -/
theorem splits_X_pow_sub_one_padic {n : ℕ} (hn0 : n ≠ 0) (hn : n ∣ ℓ - 1) :
    (X ^ n - 1 : ℚ_[ℓ][X]).roots.card = n ∧ (X ^ n - 1 : ℚ_[ℓ][X]).roots.Nodup := by
  have : NeZero n := ⟨hn0⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padic (ℓ := ℓ) hn
  refine ⟨?_, ?_⟩
  · simpa [nthRoots] using hζ.card_nthRoots_one
  · simpa [nthRoots] using hζ.nthRoots_one_nodup

/-- Given `ι : ℚ_[ℓ] →+* ℂ` and `p - 1 ∣ ℓ - 1`, the group hom
`(ZMod p)ˣ →* ℚ_[ℓ]ˣ` transporting a Dirichlet character `χ` modulo the prime `p`. -/
noncomputable def DirichletChar.adicLiftUnits (ι : ℚ_[ℓ] →+* ℂ) {p : ℕ} [Fact p.Prime]
    (h : p - 1 ∣ ℓ - 1) (χ : DirichletCharacter ℂ p) : (ZMod p)ˣ →* ℚ_[ℓ]ˣ :=
  MulChar.toUnitHom (MulChar.adicLift ι (K := ZMod p) (by simpa [ZMod.card] using h) χ)

/-- Compatibility of the transported character with `ι`. -/
theorem DirichletChar.ι_adicLiftUnits (ι : ℚ_[ℓ] →+* ℂ) {p : ℕ} [Fact p.Prime]
    (h : p - 1 ∣ ℓ - 1) (χ : DirichletCharacter ℂ p) (u : (ZMod p)ˣ) :
    ι (DirichletChar.adicLiftUnits ι h χ u : ℚ_[ℓ]) = χ u := by
  simp only [adicLiftUnits, MulChar.coe_toUnitHom]
  exact MulChar.ι_adicLift ι _ χ u

end DirichletWeylBound.CharSum
