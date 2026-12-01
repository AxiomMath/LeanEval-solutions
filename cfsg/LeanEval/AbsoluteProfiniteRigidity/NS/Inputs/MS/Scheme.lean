module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Defs

/-!
# Natural schemes: counting maximal supplements by canonical structures

`BLUEPRINT-MSClassical.md`.  For a finite simple group `S`, a *natural scheme* on a set `D` of
subgroups attaches to every `L ∈ D` a subgroup `X L` with `L ≤ X L < S` such that every
automorphism fixing `L` fixes `X L`, and the subgroups `X L` fall into `≤ B` `Aut S`-orbits.
If schemes cover all characteristically simple subgroups, then in every almost simple `A` with
socle `≅ S` the maximal supplements of the socle fall into `≤ |Out S| · Σ B_i` classes:
`M ∩ S ≠ 1` (`LieC.inf_ne_bot`), a minimal normal subgroup `L` of `M` in `M ∩ S` is
characteristically simple, `M` normalises `X L` (conjugation by `m ∈ M` fixes `L`), so
`M = N_A(X L)` (`LieC.eq_normalizer_of_le`); an `Aut S`-orbit of `X`'s gives `≤ |Out S|` classes.
-/

@[expose] public section

namespace NikolovSegal.MS

open NikolovSegal.RelComm

universe u v

/-- `L` is non-trivial and characteristically simple in the form used here: elementary abelian of
prime exponent, or an internal direct product of non-abelian simple groups. -/
def IsCharSimpleSub {S : Type v} [Group S] (L : Subgroup S) : Prop :=
  L ≠ ⊥ ∧ ((IsMulCommutative L ∧ ∃ r : ℕ, r.Prime ∧ ∀ x ∈ L, x ^ r = 1) ∨
    ∃ (m : ℕ) (T : Fin m → Subgroup S), 1 ≤ m ∧ ONS.SimpleProdIn L L m T)

/-- A natural scheme on `D` with `≤ B` orbits. -/
def HasScheme {S : Type v} [Group S] (D : Set (Subgroup S)) (B : ℕ) : Prop :=
  ∃ X : Subgroup S → Subgroup S,
    (∀ L ∈ D, L ≤ X L ∧ X L ≠ ⊤) ∧
    (∀ (α : MulAut S) (L : Subgroup S), L ∈ D → L.map α.toMonoidHom = L →
      (X L).map α.toMonoidHom = X L) ∧
    ∃ R : Set (Subgroup S), Nat.card R ≤ B ∧
      ∀ L ∈ D, ∃ r ∈ R, ∃ α : MulAut S, r.map α.toMonoidHom = X L

/-- All maximal supplements of the socle (any index) lie in `≤ B` classes. -/
def ClassBoundConst (B : ℕ) (S : Type v) [Group S] : Prop :=
  ∀ (A : Type u) [Group A] [Finite A] (S' : Subgroup A), IsASSocle S' → Nonempty (S' ≃* S) →
    ∃ R : Set (Subgroup A), Nat.card R ≤ B ∧ HasClassReps {M | IsCoatom M ∧ M ⊔ S' = ⊤} R

/-- Schemes are monotone in the domain and the bound. -/
theorem HasScheme.mono {S : Type v} [Group S] {D D' : Set (Subgroup S)} {B B' : ℕ}
    (h : HasScheme D B) (hD : D' ⊆ D) (hB : B ≤ B') : HasScheme D' B' := by
  obtain ⟨X, h1, h2, R, hR, h3⟩ := h
  exact ⟨X, fun L hL => h1 L (hD hL), fun α L hL => h2 α L (hD hL), R, hR.trans hB,
    fun L hL => h3 L (hD hL)⟩

/-- Two schemes combine on the union of the domains (take `X` by cases; `R₁ ∪ R₂`). -/
theorem HasScheme.union {S : Type v} [Group S] {D₁ D₂ : Set (Subgroup S)} {B₁ B₂ : ℕ}
    (h₁ : HasScheme D₁ B₁) (h₂ : HasScheme D₂ B₂) : HasScheme (D₁ ∪ D₂) (B₁ + B₂) := by
  classical
  obtain ⟨X₁, a1, a2, R₁, aR, a3⟩ := h₁
  obtain ⟨X₂, b1, b2, R₂, bR, b3⟩ := h₂
  refine ⟨fun L => if L ∈ D₁ then X₁ L else X₂ L, ?_, ?_, R₁ ∪ R₂, ?_, ?_⟩
  · intro L hL
    by_cases h : L ∈ D₁
    · simpa [h] using a1 L h
    · simpa [h] using b1 L (hL.resolve_left h)
  · intro α L hL hα
    by_cases h : L ∈ D₁
    · simpa [h] using a2 α L h hα
    · simpa [h] using b2 α L (hL.resolve_left h) hα
  · have h1 : Nat.card ↥(R₁ ∪ R₂) ≤ Set.ncard R₁ + Set.ncard R₂ := by
      rw [← Nat.card_coe_set_eq]; exact Set.ncard_union_le R₁ R₂
    have := aR; have := bR
    simp only [Nat.card_coe_set_eq] at *
    omega
  · intro L hL
    by_cases h : L ∈ D₁
    · obtain ⟨r, hr, α, hα⟩ := a3 L h
      exact ⟨r, Or.inl hr, α, by simpa [h] using hα⟩
    · obtain ⟨r, hr, α, hα⟩ := b3 L (hL.resolve_left h)
      exact ⟨r, Or.inr hr, α, by simpa [h] using hα⟩

/-- From a constant bound to the `t`-form: members of `Fam S' t` have `t ≥ m` (every proper
subgroup of `S` has index `≥ m`), so `B ≤ m ^ C ≤ t ^ C`. -/
theorem classBoundT_of_classBoundConst {S : Type u} [Group S] {B m C : ℕ}
    (h : ClassBoundConst.{u} B S) (hm : ∀ H : Subgroup S, H ≠ ⊤ → m ≤ H.index)
    (hB : B ≤ m ^ C) : ClassBoundT C S := by
  intro A _ _ S' hS' ⟨e⟩ t
  obtain ⟨R, hR, hcl⟩ := h A S' hS' ⟨e⟩
  by_cases hF : (Fam S' t).Nonempty
  · obtain ⟨M, hM, hMS, hMt⟩ := hF
    have hnot : (M ⊓ S').subgroupOf S' ≠ ⊤ := by
      intro htop
      have : S' ≤ M := by
        rw [Subgroup.subgroupOf_eq_top] at htop
        exact htop.trans inf_le_left
      rw [sup_eq_left.mpr this] at hMS
      exact hM.1 hMS
    have hne : ((M ⊓ S').subgroupOf S').map e.toMonoidHom ≠ ⊤ := by
      intro h'
      apply hnot
      have := congrArg (Subgroup.comap e.toMonoidHom) h'
      rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at this
    have h1 := hm _ hne
    have h2 : (M ⊓ S').relIndex S' ≤ M.index := by
      rw [Subgroup.inf_relIndex_right]
      have hfin : M.relIndex ⊤ ≠ 0 := by
        rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
      have := Subgroup.relIndex_le_of_le_right (H := M) (K := S') (L := ⊤) le_top hfin
      rwa [Subgroup.relIndex_top_right] at this
    have h3 : (Subgroup.map e.toMonoidHom ((M ⊓ S').subgroupOf S')).index
        = (M ⊓ S').relIndex S' :=
      Subgroup.index_map_equiv (H := (M ⊓ S').subgroupOf S') e
    have hmt : m ≤ t := by
      rw [← hMt]; exact (h3 ▸ h1).trans h2
    refine ⟨R, (hR.trans hB).trans (Nat.pow_le_pow_left hmt C), ?_⟩
    intro M' hM'
    exact hcl M' ⟨hM'.1, hM'.2.1⟩
  · refine ⟨∅, by simp, ?_⟩
    intro M hM
    exact absurd ⟨M, hM⟩ hF

/-- Variant of `classBoundT_of_classBoundConst` for a polynomial minimal-index bound
`x ≤ [S : H]^k` (e.g. `q^(r+1) ≤ [S : H]^50`, `MS.minIndex_lie_pow`). -/
theorem classBoundT_of_classBoundConst_pow {S : Type u} [Group S] {B x k C : ℕ}
    (h : ClassBoundConst.{u} B S) (hm : ∀ H : Subgroup S, H ≠ ⊤ → x ≤ H.index ^ k)
    (hB : B ≤ x ^ C) : ClassBoundT (k * C) S := by
  intro A _ _ S' hS' ⟨e⟩ t
  obtain ⟨R, hR, hcl⟩ := h A S' hS' ⟨e⟩
  by_cases hF : (Fam S' t).Nonempty
  · obtain ⟨M, hM, hMS, hMt⟩ := hF
    have hnot : (M ⊓ S').subgroupOf S' ≠ ⊤ := by
      intro htop
      have : S' ≤ M := by
        rw [Subgroup.subgroupOf_eq_top] at htop
        exact htop.trans inf_le_left
      rw [sup_eq_left.mpr this] at hMS
      exact hM.1 hMS
    have hne : ((M ⊓ S').subgroupOf S').map e.toMonoidHom ≠ ⊤ := by
      intro h'
      apply hnot
      have := congrArg (Subgroup.comap e.toMonoidHom) h'
      rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at this
    have h1 := hm _ hne
    have h2 : (M ⊓ S').relIndex S' ≤ M.index := by
      rw [Subgroup.inf_relIndex_right]
      have hfin : M.relIndex ⊤ ≠ 0 := by
        rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
      have := Subgroup.relIndex_le_of_le_right (H := M) (K := S') (L := ⊤) le_top hfin
      rwa [Subgroup.relIndex_top_right] at this
    have h3 : (Subgroup.map e.toMonoidHom ((M ⊓ S').subgroupOf S')).index
        = (M ⊓ S').relIndex S' :=
      Subgroup.index_map_equiv (H := (M ⊓ S').subgroupOf S') e
    have hmt : x ≤ t ^ k := by
      rw [← hMt]; exact (h3 ▸ h1).trans (Nat.pow_le_pow_left h2 k)
    refine ⟨R, (hR.trans hB).trans ?_, ?_⟩
    · rw [pow_mul]; exact Nat.pow_le_pow_left hmt C
    intro M' hM'
    exact hcl M' ⟨hM'.1, hM'.2.1⟩
  · refine ⟨∅, by simp, ?_⟩
    intro M hM
    exact absurd ⟨M, hM⟩ hF

end NikolovSegal.MS
