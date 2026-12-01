module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.DivisorOfSectionCycle

set_option maxSynthPendingDepth 3

/-!
# Pencil model: constant sections of the affine line and pulled-back graph sections

Auxiliary pullback computations for spreading out smoothness of pencil members. The constant section
`constSec gS u : S ⟶ 𝔸¹_S` at `u ∈ K` is shown to pull back `pr^* L` to `L`, carrying the graph section to
the pencil-member section `s₀ + u • s₁`; hence vanishing of the pulled-back graph section along
`h ≫ constSec gS u` is vanishing of the member section along `h`.

## Main results
* `KLOS.Lsim.constSec` : the section `x ↦ (x, u)`.
* `KLOS.Lsim.constSecIso` : `(constSec)^* (pr^* L) ≅ L`.
* `KLOS.Lsim.constSecIso_graphSec` : the graph section pulls back to the pencil section.
* `KLOS.Lsim.pullbackGlobalSections_graphSec_iff` : vanishing along `h ≫ constSec` iff vanishing of the member section along `h`.
* `KLOS.Lsim.graphToLine_pullback_member_aux` : the pullback of `Γ → 𝔸¹` along the rational point is the member.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K]

/-- The section `x ↦ (x, u)`, `S ⟶ 𝔸¹_S`. -/
def constSec (gS : S ⟶ Spec (.of K)) (u : K) : S ⟶ 𝔸(PUnit.{u+1}; S) :=
  AffineSpace.homOfVector (𝟙 S) (fun _ => algebraMapΓ gS u)

@[reassoc (attr := simp)]
theorem constSec_over (gS : S ⟶ Spec (.of K)) (u : K) : constSec gS u ≫ lineToBase S = 𝟙 S :=
  AffineSpace.homOfVector_over _ _

theorem constSec_appTop_coord (gS : S ⟶ Spec (.of K)) (u : K) :
    (constSec gS u).appTop (AffineSpace.coord S PUnit.unit) = algebraMapΓ gS u :=
  AffineSpace.homOfVector_appTop_coord _ _ _

theorem constSec_map (gS : S ⟶ Spec (.of K)) (u : K) :
    constSec gS u ≫ AffineSpace.map PUnit.{u+1} gS = gS ≫ ratLine K u := by
  apply AffineSpace.hom_ext
  · simp [ratLine]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      constSec_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ratLine,
      AffineSpace.homOfVector_appTop_coord]
    rfl

/-- pulled back sections: bridging. -/
theorem pgs_eq_pullbackSection {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules) (s : Γ(F, ⊤)) :
    pullbackGlobalSections f F s = Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection f F s :=
  congrArg (fun ψ => ψ s) (AlgebraicGeometry.pullbackGlobalSections_eq_unit f F)

open Stacks.AlgebraicGeometry.PullbackUnit in
/-- The identification `(constSec)^* (pr^* L) ≅ L`. -/
def constSecIso (gS : S ⟶ Spec (.of K)) (u : K) (L : S.Modules) :
    (Scheme.Modules.pullback (constSec gS u)).obj ((Scheme.Modules.pullback (lineToBase S)).obj L)
      ≅ L :=
  ((Scheme.Modules.pullbackComp (constSec gS u) (lineToBase S)).app L) ≪≫
    (Scheme.Modules.pullbackCongr (constSec_over gS u)).app L ≪≫
    (Scheme.Modules.pullbackId S).app L

open Stacks.AlgebraicGeometry.PullbackUnit in
theorem constSecIso_hom_pullback (gS : S ⟶ Spec (.of K)) (u : K) (L : S.Modules)
    (s : Γ(L, ⊤)) :
    (constSecIso gS u L).hom.app ⊤
      (pullbackSection (constSec gS u) _ (pullbackSection (lineToBase S) L s)) = s := by
  have h1 := pullbackComp_hom_pullbackSection (constSec gS u) (lineToBase S) L s
  have h2 := pullbackCongr_hom_pullbackSection (constSec_over gS u) L s
  have h3 := pullbackId_hom_pullbackSection S L s
  show ((Scheme.Modules.pullbackId S).hom.app L).val.app (op ⊤)
    (((Scheme.Modules.pullbackCongr (constSec_over gS u)).hom.app L).val.app (op ⊤)
      (((Scheme.Modules.pullbackComp (constSec gS u) (lineToBase S)).hom.app L).val.app (op ⊤)
        (pullbackSection (constSec gS u) _ (pullbackSection (lineToBase S) L s)))) = s
  rw [h1, h2, h3]

theorem constSecIso_graphSec (gS : S ⟶ Spec (.of K)) (u : K) (L : S.Modules)
    (s₀ s₁ : Γ(L, ⊤)) :
    (constSecIso gS u L).hom.app ⊤ (resSec (constSec gS u) _ (graphSec L s₀ s₁)) =
      pencilSec L s₀ s₁ u gS := by
  have e0 := constSecIso_hom_pullback gS u L s₀
  have e1 := constSecIso_hom_pullback gS u L s₁
  unfold graphSec
  have hadd : ∀ (a b : Γ((Scheme.Modules.pullback (lineToBase S)).obj L, ⊤)),
      resSec (constSec gS u) _ (a + b) = resSec (constSec gS u) _ a + resSec (constSec gS u) _ b :=
    fun a b => map_add ((((Scheme.Modules.pullbackPushforwardAdjunction (constSec gS u)).unit.app
      ((Scheme.Modules.pullback (lineToBase S)).obj L)).val.app (op ⊤)).hom) a b
  rw [hadd, resSec_smul, map_add, constSec_appTop_coord, Scheme.Modules.Hom.app_smul]
  exact congrArg₂ (· + ·) e0 (congrArg (algebraMapΓ gS u • ·) e1)

/-- Vanishing of the pulled-back graph section along `h ≫ constSec` is vanishing of the pulled-back
member section along `h`. -/
theorem pullbackGlobalSections_graphSec_iff {T : Scheme.{u}} (gS : S ⟶ Spec (.of K)) (u : K)
    (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (h : T ⟶ S) :
    pullbackGlobalSections (h ≫ constSec gS u) _ (graphSec L s₀ s₁) = 0 ↔
      pullbackGlobalSections h L (pencilSec L s₀ s₁ u gS) = 0 := by
  rw [Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff]
  have := Stacks.Divisors.pullbackGlobalSections_iso_eq_zero_iff h (constSecIso gS u L)
    (pullbackGlobalSections (constSec gS u) _ (graphSec L s₀ s₁))
  rw [← this]
  have e : (constSecIso gS u L).hom.val.app (op ⊤)
      (pullbackGlobalSections (constSec gS u) _ (graphSec L s₀ s₁)) = pencilSec L s₀ s₁ u gS := by
    rw [pgs_eq_pullbackSection]
    exact constSecIso_graphSec gS u L s₀ s₁
  rw [e]

/-- The closed immersion `C_u ⟶ S` of the member. -/
abbrev memberι (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (u : K) :
    (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subscheme ⟶ S :=
  (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι

/-- The closed immersion `Γ ⟶ 𝔸¹_S`. -/
abbrev graphι (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) : graphZ L s₀ s₁ ⟶ 𝔸(PUnit.{u+1}; S) :=
  (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι

theorem graphToLine_pullback_member_aux (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (u : K) :
    ∃ e : pullback (graphToLine L s₀ s₁ gS) (ratLine K u) ≅
        (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subscheme,
      e.hom ≫ (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS =
        pullback.snd _ _ := by
  classical
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L :=
    ‹SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L›
  haveI : SheafOfModules.IsInvertible (𝔸(PUnit.{u+1}; S)).sheaf.obj
      (𝔸(PUnit.{u+1}; S)).ringCatSheaf.property
      ((Scheme.Modules.pullback (lineToBase S)).obj L) :=
    Stacks.ChernCap42.isInvertible_sheafObj_modulePullback L (lineToBase S)
  have hΓ : ∀ {T : Scheme.{u}} (w : T ⟶ 𝔸(PUnit.{u+1}; S)),
      (∃ g : T ⟶ (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subscheme,
        g ≫ (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι
          = w) ↔
        pullbackGlobalSections w _ (graphSec L s₀ s₁) = 0 :=
    fun w => (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ w).symm
  have hZ : ∀ {T : Scheme.{u}} (h : T ⟶ S),
      (∃ g : T ⟶ (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subscheme,
        g ≫ (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι = h) ↔
        pullbackGlobalSections h L (pencilSec L s₀ s₁ u gS) = 0 :=
    fun h => (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ L _ h).symm
  have hvan := fun {T : Scheme.{u}} (h : T ⟶ S) => pullbackGlobalSections_graphSec_iff gS u L s₀ s₁ h
  obtain ⟨g1, hg1⟩ := (hΓ ((Stacks.Chow.zeroSchemeOfSection S L
    (pencilSec L s₀ s₁ u gS)).subschemeι ≫ constSec gS u)).2
    ((hvan _).2 ((hZ _).1 ⟨𝟙 _, Category.id_comp _⟩))
  have hcond : g1 ≫ graphToLine L s₀ s₁ gS =
      ((Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS) ≫
        ratLine K u := by
    unfold graphToLine
    rw [← Category.assoc, hg1, Category.assoc, constSec_map, Category.assoc]
  have hkey : ∀ (c : PullbackCone (graphToLine L s₀ s₁ gS) (ratLine K u)),
      ∃ l : c.pt ⟶ (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subscheme,
        l ≫ memberι L s₀ s₁ gS u = c.fst ≫ graphι L s₀ s₁ ≫ lineToBase S ∧
        c.fst ≫ graphι L s₀ s₁ = (c.fst ≫ graphι L s₀ s₁ ≫ lineToBase S) ≫ constSec gS u ∧
        c.snd = (c.fst ≫ graphι L s₀ s₁ ≫ lineToBase S) ≫ gS := by
    intro c
    have hsnd : c.snd = (c.fst ≫ graphι L s₀ s₁ ≫ lineToBase S) ≫ gS := by
      have h1 : graphToLine L s₀ s₁ gS ≫ Line.toSpec K = graphι L s₀ s₁ ≫ lineToBase S ≫ gS := by
        unfold graphToLine
        rw [Category.assoc]
        exact congrArg (graphι L s₀ s₁ ≫ ·) (AffineSpace.map_over (n := PUnit.{u+1}) gS)
      calc c.snd = c.snd ≫ ratLine K u ≫ Line.toSpec K := by simp
        _ = c.fst ≫ graphToLine L s₀ s₁ gS ≫ Line.toSpec K := by
          rw [← Category.assoc, ← c.condition, Category.assoc]
        _ = _ := by rw [h1]; simp
    have hw : c.fst ≫ graphι L s₀ s₁ = (c.fst ≫ graphι L s₀ s₁ ≫ lineToBase S) ≫ constSec gS u := by
      refine (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).hom_ext ?_ ?_
      · have h2 : (c.fst ≫ graphι L s₀ s₁) ≫ AffineSpace.map PUnit.{u+1} gS =
            c.snd ≫ ratLine K u := by
          rw [Category.assoc]
          exact c.condition
        rw [h2, hsnd]
        simp only [Category.assoc, constSec_map]
      · simp
    have h0 : pullbackGlobalSections (c.fst ≫ graphι L s₀ s₁) _ (graphSec L s₀ s₁) = 0 :=
      (hΓ _).1 ⟨c.fst, rfl⟩
    rw [hw] at h0
    obtain ⟨l, hl⟩ := (hZ _).2 ((hvan _).1 h0)
    exact ⟨l, hl, hw, hsnd⟩
  choose lft hlft1 hlft2 hlft3 using hkey
  have hmono1 : Mono (graphι L s₀ s₁) := inferInstance
  have hmono2 : Mono (memberι L s₀ s₁ gS u) := inferInstance
  have hg1' : g1 ≫ graphι L s₀ s₁ = memberι L s₀ s₁ gS u ≫ constSec gS u := hg1
  have hlim : IsLimit (PullbackCone.mk g1 (memberι L s₀ s₁ gS u ≫ gS) hcond) := by
    refine PullbackCone.IsLimit.mk hcond lft ?_ ?_ ?_
    · intro c
      rw [← cancel_mono (graphι L s₀ s₁), Category.assoc]
      show lft c ≫ g1 ≫ graphι L s₀ s₁ = c.fst ≫ graphι L s₀ s₁
      rw [hg1', ← Category.assoc, hlft1 c]
      simpa only [Category.assoc] using (hlft2 c).symm
    · intro c
      show lft c ≫ memberι L s₀ s₁ gS u ≫ gS = c.snd
      rw [← Category.assoc, hlft1 c]
      simpa only [Category.assoc] using (hlft3 c).symm
    · intro c m hm1 hm2
      have hm1' : m ≫ g1 = c.fst := hm1
      apply (cancel_mono (memberι L s₀ s₁ gS u)).1
      rw [hlft1 c]
      have : m ≫ memberι L s₀ s₁ gS u = m ≫ g1 ≫ graphι L s₀ s₁ ≫ lineToBase S := by
        rw [← Category.assoc g1, hg1']
        simp
      rw [this, ← Category.assoc m, hm1']
  have hpb := IsPullback.of_isLimit hlim
  refine ⟨hpb.isoPullback.symm, ?_⟩
  exact hpb.isoPullback_inv_snd

end KLOS.Lsim

end
