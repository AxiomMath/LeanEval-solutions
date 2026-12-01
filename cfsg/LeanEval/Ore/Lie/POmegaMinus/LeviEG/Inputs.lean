module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Final2
public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Main
public import LeanEval.Ore.Lie.POmegaMinus.Base.Main
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin0

/-!
# Remaining inputs of the Ω⁻ Levi induction (named lemmas; sorried until proved elsewhere)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K]

/-- Rank one: every element of `Ω⁻₄` is a commutator in `Ω⁻₄` (owner: c-omega-minus-base,
`omegaMinus_base_aux`: `commutatorSet (OmegaM 1 K b c) = Set.univ`). -/
theorem omegaMinus_full_one [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Full 1 K b c := fun g hg => omegaMinus_full_one_base K b c hbc g hg

/-- Spinor-norm / Dickson compatibility of the block embedding (sorried in `Spin0`). -/
theorem omegaMinus_hS [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (M : GL (Idx m) K) (hM : M ∈ Iso m K b c)
    (h : embGL0 m K M ∈ OmegaM (m + 1) K b c) : M ∈ OmegaM m K b c :=
  omega_of_embedGL0 m hm K b c hbc M hM h

/-- The Levi block `-1`: `zlow · emb(-1) · zup` is a commutator in `Ω_{m+1}` whenever `-1 ∈ Ω_m`
(odd characteristic: `negBlock_odd`; in characteristic `2`, `-1 = 1`). -/
theorem omegaMinus_negBlock [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hq : 4 * m + 6 ≤ Nat.card K)
    {w₁ w₂ : Idx (m + 1) → K} (h₁ : IsW w₁) (h₂ : IsW w₂)
    (hneg : (-1 : GL (Idx m) K) ∈ OmegaM m K b c) :
    IsCommIn (OmegaM (m + 1) K b c) (zlow b c w₁ h₁ * embGL0 m K (-1) * zup b c w₂ h₂) := by
  by_cases h2 : (2 : K) = 0
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : (-1 : GL (Idx (m' + 1)) K) = 1 := by
      have hk : (-1 : K) = 1 := neg_eq_iff_add_eq_zero.2 (by rw [one_add_one_eq_two]; exact h2)
      ext1
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hk]
    rw [h1, map_one, mul_one]
    have hK3 : 3 ≤ Nat.card K := by omega
    obtain ⟨β, hβ⟩ := exists_ne_one_unit hK3
    obtain ⟨μ, n1, n2⟩ := exists_mu_iso b c hbc
      (isoG_of_iso' b c (omega_le_iso _ b c (one_mem (OmegaM (m' + 1) K b c)))) hq
    have := step_comm b c β hβ 1 1 (one_mem _) (one_mem _) μ n1 n2 h₁ h₂
    simpa using this
  · exact negBlock_odd hbc h2 m hm hq h₁ h₂ hneg

end CFSG.LeanEval.Ore.OmegaMinus
