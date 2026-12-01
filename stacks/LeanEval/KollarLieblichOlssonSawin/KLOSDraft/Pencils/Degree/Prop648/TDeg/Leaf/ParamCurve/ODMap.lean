module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.ODTransfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.SectionCompat

set_option maxSynthPendingDepth 3

/-!
# The map `𝒪_Γ(E_Γ) → g_* (𝒪_X(E_X)|_U)`, `h ↦ ι h`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X Γ : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Γ] [IsLocallyNoetherian Γ] [IsNormal Γ]

section
variable (U : X.Opens) (g : U.toScheme ⟶ Γ) (ιf : Γ.functionField →+* X.functionField)
    (hcompat : ∀ w : U.toScheme,
      ∃ ρ : Γ.presheaf.stalk (g w) ⟶ X.presheaf.stalk (U.ι w),
        (∀ a, algebraMap (X.presheaf.stalk (U.ι w)) X.functionField (ρ.hom a) =
          ιf (algebraMap (Γ.presheaf.stalk (g w)) Γ.functionField a)) ∧
        ∀ hx : U.ι w ∈ U, U.fromSpecStalkOfMem (U.ι w) hx ≫ g = Spec.map ρ ≫ Γ.fromSpecStalk (g w))
    (EX : Div X) (EΓ : Div Γ) (hloc : LocalGens U g ιf EX EΓ)
    (hdom : ∀ V : Γ.Opens, (V : Set Γ).Nonempty → (U.ι ''ᵁ (g ⁻¹ᵁ V) : Set X).Nonempty)

include hcompat hloc hdom

/-- Sectionwise map. -/
def phiAdd (V : Γ.Opens) : odGroup EΓ V →+ odGroup EX (U.ι ''ᵁ (g ⁻¹ᵁ V)) :=
  AddMonoidHom.mk' (fun h => ⟨ιf h.1, odCond_transfer U g ιf hcompat EX EΓ hloc hdom V h.1 h.2⟩)
    (fun a b => Subtype.ext (map_add ιf _ _))

theorem phiAdd_res {V V' : Γ.Opens} (hV : V' ≤ V) (h : odGroup EΓ V) :
    phiAdd U g ιf hcompat EX EΓ hloc hdom V' (odRes EΓ hV h) =
      odRes EX (show U.ι ''ᵁ (g ⁻¹ᵁ V') ≤ U.ι ''ᵁ (g ⁻¹ᵁ V) from
        (U.ι.opensFunctor.monotone ((Opens.map g.base).monotone hV))) (phiAdd U g ιf hcompat EX EΓ hloc hdom V h) := by
  apply Subtype.ext
  by_cases hV' : (V' : Set Γ).Nonempty
  · have hW : (U.ι ''ᵁ (g ⁻¹ᵁ V') : Set X).Nonempty := hdom V' hV'
    show ιf (odRes EΓ hV h).1 = (odRes EX _ (phiAdd U g ιf hcompat EX EΓ hloc hdom V h)).1
    rw [odRes_val_of_nonempty _ _ hV', odRes_val_of_nonempty _ _ hW]
    rfl
  · have hW : ¬ (U.ι ''ᵁ (g ⁻¹ᵁ V') : Set X).Nonempty := by
      rintro ⟨x, w, hw, rfl⟩
      exact hV' ⟨g w, hw⟩
    show ιf (odRes EΓ hV h).1 = (odRes EX _ (phiAdd U g ιf hcompat EX EΓ hloc hdom V h)).1
    rw [odRes_of_empty _ _ hV', odRes_of_empty _ _ hW]
    simp

/-- The morphism of presheaves of abelian groups. -/
theorem phiPre_naturality {V V' : (Opens Γ)ᵒᵖ} (f : V ⟶ V') :
    (OD EΓ).val.presheaf.map f ≫ AddCommGrpCat.ofHom (phiAdd U g ιf hcompat EX EΓ hloc hdom V'.unop) =
      AddCommGrpCat.ofHom (phiAdd U g ιf hcompat EX EΓ hloc hdom V.unop) ≫
        ((Scheme.Modules.pushforward g).obj ((OD EX).restrict U.ι)).val.presheaf.map f := by
  ext h
  exact congrArg Subtype.val (phiAdd_res U g ιf hcompat EX EΓ hloc hdom (leOfHom f.unop) h)

/-- The morphism of presheaves of abelian groups `OD EΓ ⟶ g_* (OD EX |_U)` induced sectionwise by `phiAdd`. -/
def phiPre : (OD EΓ).val.presheaf ⟶
    ((Scheme.Modules.pushforward g).obj ((OD EX).restrict U.ι)).val.presheaf where
  app V := AddCommGrpCat.ofHom (phiAdd U g ιf hcompat EX EΓ hloc hdom V.unop)
  naturality V V' f := phiPre_naturality U g ιf hcompat EX EΓ hloc hdom f

theorem smul_aux (V : Γ.Opens) (r' : Γ(Γ, V)) (m' : odGroup EΓ V)
    (b : Γ(X, U.ι ''ᵁ (g ⁻¹ᵁ V)))
    (hb : b = (show Γ(X, U.ι ''ᵁ (g ⁻¹ᵁ V)) from g.app V r')) :
    ιf (odGerm V r' * m'.1) = odGerm (U.ι ''ᵁ (g ⁻¹ᵁ V)) b * ιf m'.1 := by
  by_cases hV : (V : Set Γ).Nonempty
  · obtain ⟨x, w₀, hw₀, rfl⟩ := hdom V hV
    haveI : Nonempty (U.ι ''ᵁ (g ⁻¹ᵁ V)) := ⟨⟨U.ι w₀, w₀, hw₀, rfl⟩⟩
    haveI : Nonempty V := ⟨⟨g w₀, hw₀⟩⟩
    rw [odGerm_of_nonempty, odGerm_of_nonempty, map_mul, hb]
    congr 1
    exact (germ_compat U g ιf hcompat V w₀ hw₀ r').symm
  · have hW : ¬ (U.ι ''ᵁ (g ⁻¹ᵁ V) : Set X).Nonempty := by
      rintro ⟨x, w, hw, rfl⟩
      exact hV ⟨g w, hw⟩
    have hV' : ¬ Nonempty V := fun ⟨⟨y, hy⟩⟩ => hV ⟨y, hy⟩
    have hW' : ¬ Nonempty (U.ι ''ᵁ (g ⁻¹ᵁ V)) := fun ⟨⟨y, hy⟩⟩ => hW ⟨y, hy⟩
    rw [odGerm_of_isEmpty _ hV', odGerm_of_isEmpty _ hW']
    simp

theorem phiPre_smul (V : (Opens Γ)ᵒᵖ) (r : Γ.ringCatSheaf.obj.obj V)
    (m : (OD EΓ).val.presheaf.obj V) :
    (ConcreteCategory.hom ((phiPre U g ιf hcompat EX EΓ hloc hdom).app V)) (r • m) =
      r • (ConcreteCategory.hom ((phiPre U g ιf hcompat EX EΓ hloc hdom).app V)) m := by
    obtain ⟨r', hr'⟩ : ∃ r' : Γ(Γ, V.unop), r' = r := ⟨r, rfl⟩
    subst hr'
    obtain ⟨m', hm'⟩ : ∃ m' : odGroup EΓ V.unop, m' = m := ⟨m, rfl⟩
    subst hm'
    apply Subtype.ext
    have e1 : (r' • m' : odGroup EΓ V.unop).1 = odGerm V.unop r' * m'.1 := rfl
    refine (congrArg ιf e1).trans (Eq.trans ?_ (rfl :
      odGerm (U.ι ''ᵁ (g ⁻¹ᵁ V.unop)) ((U.ι.appIso (g ⁻¹ᵁ V.unop)).inv
        (g.app V.unop r')) * ιf m'.1 = _))
    have e3 : (U.ι.appIso (g ⁻¹ᵁ V.unop)).inv = 𝟙 _ := by
      rw [Scheme.Opens.ι_appIso]; rfl
    rw [e3]
    exact smul_aux U g ιf hcompat EX EΓ hloc hdom V.unop r' m' _ (ConcreteCategory.id_apply _)

/-- The morphism of presheaves of modules. -/
def phiHom : (SheafOfModules.forget _).obj (OD EΓ) ⟶
    (SheafOfModules.forget _).obj ((Scheme.Modules.pushforward g).obj ((OD EX).restrict U.ι)) :=
  PresheafOfModules.homMk (phiPre U g ιf hcompat EX EΓ hloc hdom)
    (fun V r m => phiPre_smul U g ιf hcompat EX EΓ hloc hdom V r m)

/-- The morphism of `𝒪_Γ`-modules `𝒪_Γ(E_Γ) → g_*(𝒪_X(E_X)|_U)`, `h ↦ ι h`. -/
def phi : OD EΓ ⟶ (Scheme.Modules.pushforward g).obj ((OD EX).restrict U.ι) :=
  (SheafOfModules.fullyFaithfulForget _).preimage (phiHom U g ιf hcompat EX EΓ hloc hdom)

theorem phi_app (V : Γ.Opens) (h : odGroup EΓ V) :
    (((phi U g ιf hcompat EX EΓ hloc hdom).val.app (op V)) h :
      odGroup EX (U.ι ''ᵁ (g ⁻¹ᵁ V))).1 = ιf h.1 := by
  have e : (phi U g ιf hcompat EX EΓ hloc hdom).val = phiHom U g ιf hcompat EX EΓ hloc hdom :=
    (SheafOfModules.fullyFaithfulForget _).map_preimage (phiHom U g ιf hcompat EX EΓ hloc hdom)
  rw [e]
  rfl

end

end KLOS.Pencil.ParamCurve

end