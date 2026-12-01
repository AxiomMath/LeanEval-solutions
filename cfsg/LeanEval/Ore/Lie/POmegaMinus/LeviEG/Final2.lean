module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Induction2
public import LeanEval.Ore.Lie.POmegaMinus.Bridge

/-!
# Ω⁻, large field: projective statement from the non-scalar Levi induction
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K]

theorem nfull_all [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hbase : Full 1 K b c)
    (hS : ∀ m : ℕ, 1 ≤ m → ∀ M : GL (Idx m) K, M ∈ Iso m K b c →
      embGL0 m K M ∈ OmegaM (m + 1) K b c → M ∈ OmegaM m K b c)
    (hNegB : ∀ m : ℕ, 1 ≤ m → 4 * m + 6 ≤ Nat.card K →
      ∀ {w₁ w₂ : Idx (m + 1) → K} (h₁ : IsW w₁) (h₂ : IsW w₂),
      (-1 : GL (Idx m) K) ∈ OmegaM m K b c →
      IsCommIn (OmegaM (m + 1) K b c) (zlow b c w₁ h₁ * embGL0 m K (-1) * zup b c w₂ h₂)) :
    ∀ N : ℕ, 1 ≤ N → 4 * N + 2 ≤ Nat.card K → NFull N K b c := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _ g hg _; exact hbase g hg
  | succ m hm ih =>
    intro hq
    exact nfull_succ b c hbc (by omega) hm (hS m hm) (fun hq {w₁ w₂} h₁ h₂ h => hNegB m hm hq h₁ h₂ h)
      (ih (by omega))

theorem commutatorSet_proj_of_nonscalar {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (GL ι K)) (h : ∀ g ∈ H, g ∉ StatedScalars ι K → IsCommIn H g) :
    commutatorSet (StatedProj H) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases hs : (g : GL ι K) ∈ StatedScalars ι K
  · refine ⟨1, 1, ?_⟩
    rw [commutatorElement_def]
    simp only [inv_one, mul_one]
    symm
    rw [QuotientGroup.eq_one_iff]
    exact hs
  · obtain ⟨a, ha, b, hb, hab⟩ := h g.1 g.2 hs
    refine ⟨(⟨a, ha⟩ : H), (⟨b, hb⟩ : H), ?_⟩
    have key : ((⟨a, ha⟩ : H) * (⟨b, hb⟩ : H) * (⟨a, ha⟩ : H)⁻¹ * (⟨b, hb⟩ : H)⁻¹ : H) = g :=
      Subtype.ext (by simpa using hab)
    rw [commutatorElement_def]
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, key]

/-- **Ω⁻, large field, via the non-scalar Levi induction.** -/
theorem omegaMinus_levi_largeField' [Finite K] (n : ℕ) (hn : 2 ≤ n) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hq : 4 * n ≤ Nat.card K)
    (hbase : Full 1 K b c)
    (hS : ∀ m : ℕ, 1 ≤ m → ∀ M : GL (Idx m) K, M ∈ Iso m K b c →
      embGL0 m K M ∈ OmegaM (m + 1) K b c → M ∈ OmegaM m K b c)
    (hNegB : ∀ m : ℕ, 1 ≤ m → 4 * m + 6 ≤ Nat.card K →
      ∀ {w₁ w₂ : Idx (m + 1) → K} (h₁ : IsW w₁) (h₂ : IsW w₂),
      (-1 : GL (Idx m) K) ∈ OmegaM m K b c →
      IsCommIn (OmegaM (m + 1) K b c) (zlow b c w₁ h₁ * embGL0 m K (-1) * zup b c w₂ h₂)) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus n K b c))) = Set.univ :=
  commutatorSet_proj_of_nonscalar (OmegaM (n - 1) K b c)
    (nfull_all b c hbc hbase hS hNegB (n - 1) (by omega) (by omega))

end CFSG.LeanEval.Ore.OmegaMinus
