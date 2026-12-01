module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Induction
public import LeanEval.Ore.Lie.POmegaMinus.Bridge

/-!
# Ω⁻, large field: from the Levi induction to the projective statement

The inputs of the induction that are proved elsewhere are taken as hypotheses:

* `hbase`  : `Full 1` (the rank-one case `Ω⁻₄ ≅ PSL₂(q²)`);
* `hS`     : `embGL0 M ∈ Ω_{m+1} → M ∈ Ω_m` for isometries `M` (spinor norm / Dickson invariant);
* `hNeg`   : scalar elements of `Ω_{m+1}` are commutators there.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K]

theorem full_all [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hbase : Full 1 K b c)
    (hS : ∀ m : ℕ, 1 ≤ m → ∀ M : GL (Idx m) K, M ∈ Iso m K b c →
      embGL0 m K M ∈ OmegaM (m + 1) K b c → M ∈ OmegaM m K b c)
    (hNeg : ∀ m : ℕ, 1 ≤ m → ∀ g : GL (Idx (m + 1)) K, g ∈ OmegaM (m + 1) K b c →
      g ∈ StatedScalars (Idx (m + 1)) K → IsCommIn (OmegaM (m + 1) K b c) g) :
    ∀ N : ℕ, 1 ≤ N → 4 * N + 2 ≤ Nat.card K → Full N K b c := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; exact hbase
  | succ m hm ih =>
    intro hq
    exact full_succ b c hbc (by omega) hm (hS m hm) (hNeg m hm) (ih (by omega))

theorem commutatorSet_proj_of_isComm {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (GL ι K)) (h : ∀ g ∈ H, IsCommIn H g) :
    commutatorSet (StatedProj H) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, b, hb, hab⟩ := h g.1 g.2
  refine ⟨(⟨a, ha⟩ : H), (⟨b, hb⟩ : H), ?_⟩
  have key : ((⟨a, ha⟩ : H) * (⟨b, hb⟩ : H) * (⟨a, ha⟩ : H)⁻¹ * (⟨b, hb⟩ : H)⁻¹ : H) = g :=
    Subtype.ext (by simpa using hab)
  rw [commutatorElement_def]
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, key]

/-- **Ω⁻, large field, via the Levi induction.** For `Ω⁻_{2n}(K)` with `|K| ≥ 4n` (dimension
`2n`), assuming the base case, the spinor-norm compatibility and the scalar case. -/
theorem omegaMinus_levi_largeField [Finite K] (n : ℕ) (hn : 2 ≤ n) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hq : 4 * n ≤ Nat.card K)
    (hbase : Full 1 K b c)
    (hS : ∀ m : ℕ, 1 ≤ m → ∀ M : GL (Idx m) K, M ∈ Iso m K b c →
      embGL0 m K M ∈ OmegaM (m + 1) K b c → M ∈ OmegaM m K b c)
    (hNeg : ∀ m : ℕ, 1 ≤ m → ∀ g : GL (Idx (m + 1)) K, g ∈ OmegaM (m + 1) K b c →
      g ∈ StatedScalars (Idx (m + 1)) K → IsCommIn (OmegaM (m + 1) K b c) g) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus n K b c))) = Set.univ :=
  commutatorSet_proj_of_isComm (OmegaM (n - 1) K b c)
    (full_all b c hbc hbase hS hNeg (n - 1) (by omega) (by omega))

end CFSG.LeanEval.Ore.OmegaMinus
