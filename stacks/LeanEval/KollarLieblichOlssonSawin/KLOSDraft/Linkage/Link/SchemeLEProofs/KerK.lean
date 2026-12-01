module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.KerUnits

set_option maxSynthPendingDepth 3

/-!
# `N ∩ k^× = 1` when `T₁ ∩ T₂ ≠ ∅`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- `N = ker(Γ(T₁)ˣ → Γ(T₁ ∩ T₂)ˣ)`. -/
def kerUnits (Z W₁ W₂ : Set X) : Subgroup Γ(interSch Z W₁, ⊤)ˣ :=
  (Units.map (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop.hom.toMonoidHom).ker

theorem kerUnits_inf_K {Z W₁ W₂ : Set X} (hZc : GeomConn f Z)
    (hne : Nonempty ((Limits.pullback (ιT Z W₁) (ιT Z W₂) : Scheme.{u}))) :
    kerUnits Z W₁ W₂ ⊓ (LP.unitsMap Z W₁ (LP.fstI Z W₁)).range = ⊥ := by
  letI algZ := gammaAlg (redSubι Z ≫ f)
  letI algB := gammaAlg (ιT Z W₁ ≫ f)
  letI algC := gammaAlg (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂) ≫ ιT Z W₁ ≫ f)
  haveI : Nontrivial Γ(Limits.pullback (ιT Z W₁) (ιT Z W₂), ⊤) := by
    have : Nonempty (⊤ : (Limits.pullback (ιT Z W₁) (ιT Z W₂)).Opens) :=
      ⟨⟨hne.some, trivial⟩⟩
    infer_instance
  rw [eq_bot_iff]
  rintro u ⟨hu, ⟨v, rfl⟩⟩
  rw [Subgroup.mem_bot]
  obtain ⟨c, hc⟩ := hZc.2 (v : Γ(redSub Z, ⊤))
  have h1 := LP.appTop_algebraMap (LP.fstI Z W₁) (redSubι Z ≫ f) (ιT Z W₁ ≫ f)
    (by rw [← Category.assoc]; rfl) c
  have h2 := LP.appTop_algebraMap (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)) (ιT Z W₁ ≫ f)
    (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂) ≫ ιT Z W₁ ≫ f) rfl c
  have hu' : (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)).appTop.hom
      ((LP.unitsMap Z W₁ (LP.fstI Z W₁) v : Γ(interSch Z W₁, ⊤))) = 1 := by
    exact congrArg Units.val (MonoidHom.mem_ker.1 hu)
  have hval : (LP.unitsMap Z W₁ (LP.fstI Z W₁) v : Γ(interSch Z W₁, ⊤)) =
      algebraMap k Γ(interSch Z W₁, ⊤) c := by
    rw [← h1, hc]; rfl
  rw [hval, h2] at hu'
  have hc1 : c = 1 := (algebraMap k Γ(Limits.pullback (ιT Z W₁) (ιT Z W₂), ⊤)).injective
    (by rw [hu', map_one])
  subst hc1
  have hv1 : (v : Γ(redSub Z, ⊤)) = 1 := by rw [← hc, map_one]
  have : v = 1 := Units.ext hv1
  rw [this, map_one]

theorem nonempty_pullback {Z W₁ W₂ : Set X} (hZ : IsClosed Z) (hW₁ : IsClosed W₁)
    (hW₂ : IsClosed W₂) (hsupp : Z ∩ W₁ = Z ∩ W₂) (hne : (Z ∩ W₁).Nonempty) :
    Nonempty ((Limits.pullback (ιT Z W₁) (ιT Z W₂) : Scheme.{u})) := by
  obtain ⟨x, hx⟩ := hne
  rw [← LP.range_ιT hZ hW₁] at hx
  obtain ⟨t, rfl⟩ := hx
  have h2 : ιT Z W₁ t ∈ Set.range (ιT Z W₂) := by
    rw [LP.range_ιT hZ hW₂, ← hsupp, ← LP.range_ιT hZ hW₁]; exact ⟨t, rfl⟩
  have : t ∈ Set.range (Limits.pullback.fst (ιT Z W₁) (ιT Z W₂)) := by
    rw [Scheme.Pullback.range_fst]; exact h2
  obtain ⟨y, -⟩ := this
  exact ⟨y⟩

end KLOS.Link.SLE

end
