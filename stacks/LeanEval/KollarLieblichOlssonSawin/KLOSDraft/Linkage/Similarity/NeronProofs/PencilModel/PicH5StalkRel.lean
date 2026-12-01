module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormNonbase
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback

set_option maxSynthPendingDepth 3

/-!
# `PicH5StalkRel`: the relation `a + τ b = 0` in the stalk of `W = Γ|_{U₀}`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

/-- The stalk map of `f` at `w`, transported along `f w = x` to a ring map out of the stalk at `x`. -/
def stalkMapOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) (w : X) (x : Y) (hx : f.base w = x) :
    Y.presheaf.stalk x →+* X.presheaf.stalk w :=
  hx ▸ (f.stalkMap w).hom

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens}

/-- The inclusion `W ⟶ 𝔸¹_S`. -/
abbrev graphOverF (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K))
    (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) :
    graphOver L s₀ s₁ gS Uo ⟶ 𝔸(PUnit.{u+1}; S) :=
  (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι ≫ graphIotaV L s₀ s₁

/-- The germ at `w` of the coordinate `t` of `𝔸¹_S`, pulled back to `W`. -/
def tauAt (w : graphOver L s₀ s₁ gS Uo) : (graphOver L s₀ s₁ gS Uo).presheaf.stalk w :=
  ((graphOver L s₀ s₁ gS Uo).presheaf.germ ⊤ w trivial).hom
    ((graphOverF L s₀ s₁ gS Uo).appTop (AffineSpace.coord S PUnit.unit))

theorem stalkMapOfEq_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (w : X) (x : Y) (hx : f.base w = x)
    (r : Γ(Y, ⊤)) :
    stalkMapOfEq f w x hx ((Y.presheaf.germ ⊤ x trivial).hom r) =
      (X.presheaf.germ ⊤ w trivial).hom (f.appTop r) := by
  subst hx
  exact ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap f ⊤ w trivial) r

theorem stalk_relation_aux (w : graphOver L s₀ s₁ gS Uo) {x : S}
    (hx : graphOverToS L s₀ s₁ gS Uo w = x)
    (e : L.presheaf.stalk x) (he : IsStalkBasis L x e) (a b : S.presheaf.stalk x)
    (ha : (L.presheaf.Γgerm x).hom s₀ = a • e) (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) :
    stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx a +
      tauAt w * stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w x hx b = 0 := by
  subst hx
  have hz := (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁) (graphOverF L s₀ s₁ gS Uo)).1
    ⟨(graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι, rfl⟩
  have hz' : pullbackGlobalSections (graphOverToS L s₀ s₁ gS Uo) L s₀ + (graphOverF L s₀ s₁ gS Uo).appTop
      (AffineSpace.coord S PUnit.unit) • pullbackGlobalSections (graphOverToS L s₀ s₁ gS Uo) L s₁ = 0 := hz
  have hbasis := Stacks.Divisors.IsStalkBasis.pullbackStalk (p := (graphOverToS L s₀ s₁ gS Uo)) (L := L) (x := w) he
  have hgerm : ∀ (s : Γ(L, ⊤)) (c : S.presheaf.stalk ((graphOverToS L s₀ s₁ gS Uo).base w)),
      (L.presheaf.Γgerm ((graphOverToS L s₀ s₁ gS Uo).base w)).hom s = c • e →
      (((Scheme.Modules.pullback (graphOverToS L s₀ s₁ gS Uo)).obj L).presheaf.Γgerm w).hom (pullbackGlobalSections (graphOverToS L s₀ s₁ gS Uo) L s) =
        (stalkMapOfEq (graphOverToS L s₀ s₁ gS Uo) w _ rfl c) • Stacks.Divisors.pullbackStalk (graphOverToS L s₀ s₁ gS Uo) L w e := by
    intro s c hs
    have h1 := Stacks.Divisors.pullbackStalk_germ (graphOverToS L s₀ s₁ gS Uo) L w ⊤ trivial s
    have h2 : (((Scheme.Modules.pullback (graphOverToS L s₀ s₁ gS Uo)).obj L).presheaf.Γgerm w).hom (pullbackGlobalSections (graphOverToS L s₀ s₁ gS Uo) L s) =
        Stacks.Divisors.pullbackStalk (graphOverToS L s₀ s₁ gS Uo) L w ((L.presheaf.Γgerm ((graphOverToS L s₀ s₁ gS Uo).base w)).hom s) := by
      rw [pgs_eq_pullbackSection]
      exact h1.symm
    rw [h2, hs, Stacks.Divisors.pullbackStalk_smul]
    rfl
  have h2 := congrArg (((Scheme.Modules.pullback (graphOverToS L s₀ s₁ gS Uo)).obj L).presheaf.Γgerm w).hom hz'
  rw [map_add, map_zero] at h2
  have h3 : (((Scheme.Modules.pullback (graphOverToS L s₀ s₁ gS Uo)).obj L).presheaf.Γgerm w).hom
      ((graphOverF L s₀ s₁ gS Uo).appTop (AffineSpace.coord S PUnit.unit) •
        pullbackGlobalSections (graphOverToS L s₀ s₁ gS Uo) L s₁) =
      tauAt w • (((Scheme.Modules.pullback (graphOverToS L s₀ s₁ gS Uo)).obj L).presheaf.Γgerm w).hom
        (pullbackGlobalSections (graphOverToS L s₀ s₁ gS Uo) L s₁) :=
    Stacks.ModuleStalk.germ_smul _ w ⊤ trivial _ _
  rw [h3, hgerm s₀ a ha, hgerm s₁ b hb, smul_smul, ← add_smul] at h2
  exact hbasis.injective (h2.trans (zero_smul _ _).symm)

end KLOS.Lsim

end
