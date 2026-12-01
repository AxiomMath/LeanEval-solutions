module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Union
public import StacksFrontier.AlgebraicGeometry.SectionPowerOverOpen.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.PullbackComp
public import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Sections
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization

set_option maxSynthPendingDepth 3

/-!
# Powers of sections along a morphism: the construction (H4 helper)

For `N` an `𝒪_S`-module we use the left-bracketed tensor power `pobj N j = N^{⊗ (j+1)}` in the
`sheafTensor` spelling, the global-section power `psec N u j = u ⊗ … ⊗ u`, the comparison
`pq f N j : f^*(N^{⊗ (j+1)}) ≅ (f^* N)^{⊗ (j+1)}` (built from Stacks 01CD), and prove

* `pq_psec`: `pq` carries the pullback of `u^{⊗}` to `(f^* u)^{⊗}`;
* `gpq_comp`/`pq_comp`: `pq` is compatible with the composition isomorphism of pullbacks;
* `gmap_pE`/`nv_psec`: the bridge to `Stacks.TensorSectionPower.powObj`/`secPow`, whence the
  nonvanishing locus of a power equals that of the section.

`Pp` is the power operation `Γ(ι^*L^m) → Γ(ι^*L^{m(j+1)})` of `KLOS.Link.Lift.exists_secPow`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample MonoidalCategory
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.Pow

open AlgebraicGeometry.Scheme.Modules (tensorBifunctor)
open Stacks.AlgebraicGeometry.ModuleLimits (pullbackTensorIso)
open Stacks.SheafOfModules (tensorSectionsAt)

variable {S T X : Scheme.{u}}

section Generic

variable {C D : Type*} [Category C] [Category D]

/-- `(j+1)`-fold left-bracketed tensor power for a tensor bifunctor. -/
def gpobj (T : D ⥤ D ⥤ D) (A : D) : ℕ → D
  | 0 => A
  | j + 1 => (T.obj (gpobj T A j)).obj A

/-- comparison `G (A^{⊗ (j+1)}) ≅ (G A)^{⊗ (j+1)}`. -/
def gpq (G : D ⥤ C) (TD : D ⥤ D ⥤ D) (TC : C ⥤ C ⥤ C)
    (tI : ∀ A B : D, G.obj ((TD.obj A).obj B) ≅ (TC.obj (G.obj A)).obj (G.obj B)) (A : D) :
    ∀ j : ℕ, G.obj (gpobj TD A j) ≅ gpobj TC (G.obj A) j
  | 0 => Iso.refl _
  | j + 1 => tI _ A ≪≫ (TC.flip.obj (G.obj A)).mapIso (gpq G TD TC tI A j)

/-- functorial action on powers. -/
def gpmap (T : C ⥤ C ⥤ C) {A B : C} (φ : A ⟶ B) : ∀ j : ℕ, gpobj T A j ⟶ gpobj T B j
  | 0 => φ
  | j + 1 => (T.map (gpmap T φ j)).app A ≫ (T.obj (gpobj T B j)).map φ

/-- Coherence of the power comparisons with a composition isomorphism. -/
theorem gpq_comp {D0 D1 D2 : Type*} [Category D0] [Category D1] [Category D2]
    (Gg : D0 ⥤ D1) (Gf : D1 ⥤ D2) (Gfg : D0 ⥤ D2)
    (T0 : D0 ⥤ D0 ⥤ D0) (T1 : D1 ⥤ D1 ⥤ D1) (T2 : D2 ⥤ D2 ⥤ D2)
    (tg : ∀ A B : D0, Gg.obj ((T0.obj A).obj B) ≅ (T1.obj (Gg.obj A)).obj (Gg.obj B))
    (tf : ∀ A B : D1, Gf.obj ((T1.obj A).obj B) ≅ (T2.obj (Gf.obj A)).obj (Gf.obj B))
    (tfg : ∀ A B : D0, Gfg.obj ((T0.obj A).obj B) ≅ (T2.obj (Gfg.obj A)).obj (Gfg.obj B))
    (κ : ∀ X : D0, Gf.obj (Gg.obj X) ⟶ Gfg.obj X)
    (hnat : ∀ (A A' B : D1) (u : A ≅ A'),
      Gf.map ((T1.map u.hom).app B) ≫ (tf A' B).hom =
        (tf A B).hom ≫ (T2.map (Gf.map u.hom)).app (Gf.obj B))
    (hcomp : ∀ A B : D0, κ ((T0.obj A).obj B) ≫ (tfg A B).hom =
      Gf.map (tg A B).hom ≫ (tf (Gg.obj A) (Gg.obj B)).hom ≫
        (T2.map (κ A)).app (Gf.obj (Gg.obj B)) ≫ (T2.obj (Gfg.obj A)).map (κ B))
    (A : D0) : ∀ j : ℕ,
    κ (gpobj T0 A j) ≫ (gpq Gfg T0 T2 tfg A j).hom =
      Gf.map (gpq Gg T0 T1 tg A j).hom ≫ (gpq Gf T1 T2 tf (Gg.obj A) j).hom ≫
        gpmap T2 (κ A) j
  | 0 => by
    simp [gpq, gpmap, gpobj]
  | j + 1 => by
    have IH := gpq_comp Gg Gf Gfg T0 T1 T2 tg tf tfg κ hnat hcomp A j
    have hn := hnat _ _ (Gg.obj A) (gpq Gg T0 T1 tg A j)
    have e1 := (T2.map (gpq Gfg T0 T2 tfg A j).hom).naturality (κ A)
    have e2 : (T2.map (κ (gpobj T0 A j))).app (Gf.obj (Gg.obj A)) ≫
        (T2.map (gpq Gfg T0 T2 tfg A j).hom).app (Gf.obj (Gg.obj A)) =
        (T2.map (Gf.map (gpq Gg T0 T1 tg A j).hom)).app (Gf.obj (Gg.obj A)) ≫
        (T2.map (gpq Gf T1 T2 tf (Gg.obj A) j).hom).app (Gf.obj (Gg.obj A)) ≫
        (T2.map (gpmap T2 (κ A) j)).app (Gf.obj (Gg.obj A)) := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, IH]
      simp only [Functor.map_comp, NatTrans.comp_app]
    simp only [gpq, gpmap, gpobj, Iso.trans_hom, Functor.mapIso_hom, Functor.flip_obj_map,
      Functor.map_comp, Category.assoc]
    rw [← Category.assoc (κ _), hcomp]
    simp only [Category.assoc]
    rw [reassoc_of% hn, e1, reassoc_of% e2]

end Generic

/-- `(j+1)`-fold tensor power, left bracketed, in the `sheafTensor` spelling. -/
abbrev pobj (A : S.Modules) (j : ℕ) : S.Modules := gpobj (tensorBifunctor S) A j

/-- comparison `f^* (A^{⊗ (j+1)}) ≅ (f^* A)^{⊗ (j+1)}`. -/
abbrev pq (f : T ⟶ S) (A : S.Modules) (j : ℕ) :
    (Scheme.Modules.pullback f).obj (pobj A j) ≅ pobj ((Scheme.Modules.pullback f).obj A) j :=
  gpq (Scheme.Modules.pullback f) (tensorBifunctor S) (tensorBifunctor T)
    (fun A B => pullbackTensorIso f A B) A j

theorem pq_comp {W Y Z : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z) (A : Z.Modules) (j : ℕ) :
    (Scheme.Modules.pullbackComp f g).hom.app (pobj A j) ≫ (pq (f ≫ g) A j).hom =
      (Scheme.Modules.pullback f).map (pq g A j).hom ≫
        (pq f ((Scheme.Modules.pullback g).obj A) j).hom ≫
          gpmap (tensorBifunctor W) ((Scheme.Modules.pullbackComp f g).hom.app A) j :=
  gpq_comp (Scheme.Modules.pullback g) (Scheme.Modules.pullback f)
    (Scheme.Modules.pullback (f ≫ g)) (tensorBifunctor Z) (tensorBifunctor Y) (tensorBifunctor W)
    (fun A B => pullbackTensorIso g A B) (fun A B => pullbackTensorIso f A B)
    (fun A B => pullbackTensorIso (f ≫ g) A B)
    (fun X => (Scheme.Modules.pullbackComp f g).hom.app X)
    (fun A A' B u => Scheme.Modules.pullbackTensorPowerIso_comp_aux_nat (Scheme.Modules.pullback f)
      (tensorBifunctor W) (tensorBifunctor Y) u (pullbackTensorIso f A B).hom
      (pullbackTensorIso f A' B).hom ((Stacks.RingedSpace.comparisonNatTrans f.toLRSHom.toShHom).naturality _))
    (fun A B => Scheme.Modules.pullbackTensorIso_comp f g A B) A j

/-- functorial action of a module morphism on `pobj`. -/
abbrev pmap {A B : S.Modules} (φ : A ⟶ B) (j : ℕ) : pobj A j ⟶ pobj B j :=
  gpmap (tensorBifunctor S) φ j

/-- Product of two global sections. -/
def tsec (S : Scheme.{u}) (F G : S.Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    Γ(((tensorBifunctor S).obj F).obj G, ⊤) :=
  tensorSectionsAt S.sheaf.obj S.ringCatSheaf.property (op ⊤) F G s t

/-- the `(j+1)`-st power of a global section. -/
def psec (A : S.Modules) (u : Γ(A, ⊤)) : ∀ j : ℕ, Γ(pobj A j, ⊤)
  | 0 => u
  | j + 1 => tsec S (pobj A j) A (psec A u j) u

/-- Global sections map. -/
def gmap {A B : S.Modules} (φ : A ⟶ B) (s : Γ(A, ⊤)) : Γ(B, ⊤) :=
  ConcreteCategory.hom (Scheme.Modules.Hom.app φ ⊤) s

theorem gmap_tensor {F F' G G' : S.Modules} (f : F ⟶ F') (g : G ⟶ G') (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gmap (((tensorBifunctor S).map f).app G ≫ ((tensorBifunctor S).obj F').map g)
      (tsec S F G s t) = tsec S F' G' (gmap f s) (gmap g t) := by
  have h1 : ((tensorBifunctor S).map f).app G ≫ ((tensorBifunctor S).obj F').map g =
      (Functor.uncurry.obj (tensorBifunctor S)).map ((f, g) : (F, G) ⟶ (F', G')) := rfl
  refine (congrArg (fun m : ((tensorBifunctor S).obj F).obj G ⟶ ((tensorBifunctor S).obj F').obj G' => gmap m
    (tsec S F G s t)) h1).trans ?_
  refine (congrArg (fun m : ((tensorBifunctor S).obj F).obj G ⟶ ((tensorBifunctor S).obj F').obj G' => gmap m
    (tsec S F G s t))
    (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ f g)).trans ?_
  exact (Stacks.SheafOfModules.toSheafify_app_map_obj (O := S.presheaf)
    (hO := Stacks.SheafInternalHom.isSheaf_structureRingPresheaf S)
    (f := PresheafOfModules.tensorHom f.val g.val) (op ⊤) (s ⊗ₜ[Γ(S, ⊤)] t)).trans rfl

theorem gmap_psec {A B : S.Modules} (φ : A ⟶ B) (u : Γ(A, ⊤)) (j : ℕ) :
    gmap (pmap φ j) (psec A u j) = psec B (gmap φ u) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change _ = tsec S (pobj B j) B (psec B (gmap φ u) j) (gmap φ u)
    rw [← ih]
    exact gmap_tensor (pmap φ j) φ _ _

theorem gmap_comp {A B C : S.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (s : Γ(A, ⊤)) :
    gmap (φ ≫ ψ) s = gmap ψ (gmap φ s) := rfl

theorem gmap_id (A : S.Modules) (s : Γ(A, ⊤)) : gmap (𝟙 A) s = s := rfl

theorem pq_succ_hom (f : T ⟶ S) (A : S.Modules) (j : ℕ) :
    (pq f A (j + 1)).hom = (pullbackTensorIso f (pobj A j) A).hom ≫
      ((tensorBifunctor T).map (pq f A j).hom).app ((Scheme.Modules.pullback f).obj A) := rfl

theorem gmap_whiskerRight {F F' : S.Modules} (f : F ⟶ F') (G : S.Modules) (s : Γ(F, ⊤))
    (t : Γ(G, ⊤)) :
    gmap (((tensorBifunctor S).map f).app G) (tsec S F G s t) = tsec S F' G (gmap f s) t := by
  have := gmap_tensor f (𝟙 G) s t
  have e : ((tensorBifunctor S).map f).app G ≫ ((tensorBifunctor S).obj F').map (𝟙 G) =
      ((tensorBifunctor S).map f).app G :=
    (congrArg (fun m => ((tensorBifunctor S).map f).app G ≫ m)
      (CategoryTheory.Functor.map_id ((tensorBifunctor S).obj F') G)).trans (Category.comp_id _)
  exact (congrArg (fun m : ((tensorBifunctor S).obj F).obj G ⟶ ((tensorBifunctor S).obj F').obj G =>
    gmap m (tsec S F G s t)) e).symm.trans this

theorem pq_psec (f : T ⟶ S) (A : S.Modules) (u : Γ(A, ⊤)) (j : ℕ) :
    gmap (pq f A j).hom (ConcreteCategory.hom (pullbackGlobalSections f (pobj A j)) (psec A u j)) =
      psec _ (ConcreteCategory.hom (pullbackGlobalSections f A) u) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt f (pobj A j) A
      (psec A u j) u
    have h2 := gmap_whiskerRight (pq f A j).hom ((Scheme.Modules.pullback f).obj A)
      (ConcreteCategory.hom (pullbackGlobalSections f (pobj A j)) (psec A u j))
      (ConcreteCategory.hom (pullbackGlobalSections f A) u)
    rw [ih] at h2
    exact (congrArg (gmap (((tensorBifunctor T).map (pq f A j).hom).app
      ((Scheme.Modules.pullback f).obj A))) h1).trans h2

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

open Stacks.TensorSectionPower (powObj secPow)

/-- bridge to Stacks' left-bracketed power object. -/
def pE (A : S.Modules) : ∀ j : ℕ, pobj A j ≅ powObj A j
  | 0 => Iso.refl _
  | j + 1 => ((tensorBifunctor S).flip.obj A).mapIso (pE A j) ≪≫
      Stacks.SectionTensorFormula.tensorSheafIsoTensorObj S.presheaf
        (Stacks.SectionTensorFormula.schemeSheafCondition S) (powObj A j) A

theorem gmap_pE (A : S.Modules) (u : Γ(A, ⊤)) (j : ℕ) :
    gmap (pE A j).hom (psec A u j) = secPow A u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := gmap_whiskerRight (pE A j).hom A (psec A u j) u
    rw [ih] at h
    exact congrArg (gmap (Stacks.SectionTensorFormula.tensorSheafIsoTensorObj S.presheaf
      (Stacks.SectionTensorFormula.schemeSheafCondition S) (powObj A j) A).hom) h

theorem gmap_hom_inv {A B : S.Modules} (e : A ≅ B) (x : Γ(A, ⊤)) :
    gmap e.inv (gmap e.hom x) = x := by
  rw [← gmap_comp, e.hom_inv_id, gmap_id]

theorem nv_psec (A : S.Modules) [IsInvertibleModule S A] (u : Γ(A, ⊤)) (j : ℕ) :
    nonvanishingLocus (pobj A j) (psec A u j) = nonvanishingLocus A u := by
  have h1 : psec A u j = gmap (pE A j).symm.hom (secPow A u j) := by
    rw [← gmap_pE, Iso.symm_hom, gmap_hom_inv]
  rw [h1]
  exact (nonvanishingLocus_congr (pE A j).symm _).trans
    (Stacks.TensorSectionPower.nonvanishingLocus_secPow A u j)

section Main

variable (L : X.Modules) [IsInvertibleModule X L] (m j : ℕ)

/-- The iso `N^{⊗ (j+1)} ≅ L^{m (j+1)}` on `X`. -/
def Φ : pobj (tensorPowModule X L (m : ℤ)) j ≅ tensorPowModule X L ((m * (j + 1) : ℕ) : ℤ) :=
  pE _ j ≪≫ Stacks.SectionPowerOverOpen.powSectionOnIso L m j

theorem gmap_Φ (t : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    gmap (Φ L m j).hom (psec _ t j) = Stacks.SectionPowerOverOpen.powSectionOn L m t j := by
  have := gmap_pE (tensorPowModule X L (m : ℤ)) t j
  exact congrArg (gmap (Stacks.SectionPowerOverOpen.powSectionOnIso L m j).hom) this

/-- The power map on sections along `ι`. -/
def Pp {T : Scheme.{u}} (ι : T ⟶ X) (s : SecAlong ι L m) : SecAlong ι L (m * (j + 1)) :=
  gmap ((Scheme.Modules.pullback ι).map (Φ L m j).hom)
    (gmap (pq ι (tensorPowModule X L (m : ℤ)) j).inv (psec _ s j))

theorem Pp_pGS {T : Scheme.{u}} (ι : T ⟶ X) (t : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    Pp L m j ι (pullbackGlobalSections ι _ t) =
      pullbackGlobalSections ι _ (Stacks.SectionPowerOverOpen.powSectionOn L m t j) := by
  unfold Pp
  rw [← pq_psec ι (tensorPowModule X L (m : ℤ)) t j, gmap_hom_inv]
  exact (Stacks.Chow.SectionZeroScheme.pullback_map_app_pullbackGlobalSections ι
    (Φ L m j).hom (psec _ t j)).trans (congrArg _ (gmap_Φ L m j t))

theorem Pp_res {S T : Scheme.{u}} (f : S ⟶ X) (g : T ⟶ S) (s : SecAlong f L m) :
    Pp L m j (g ≫ f) (resAlong f g L m s) = resAlong f g L (m * (j + 1)) (Pp L m j f s) := by
  set N := tensorPowModule X L (m : ℤ) with hN
  -- the section `τ'` of `f^*(N^{⊗ (j+1)})`
  set τ := psec ((Scheme.Modules.pullback f).obj N) s j with hτ
  set τ' := gmap (pq f N j).inv τ with hτ'
  have hτ'' : gmap (pq f N j).hom τ' = τ := gmap_hom_inv (pq f N j).symm τ
  have h0 : resAlong f g L m s = gmap ((Scheme.Modules.pullbackComp g f).hom.app N)
      (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj N)) s) := rfl
  have hp : ConcreteCategory.hom (pullbackGlobalSections g (pobj ((Scheme.Modules.pullback f).obj N) j)) τ =
      gmap ((Scheme.Modules.pullback g).map (pq f N j).hom)
        (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj (pobj N j))) τ') := by
    rw [← hτ'']
    exact (Stacks.Chow.SectionZeroScheme.pullback_map_app_pullbackGlobalSections g (pq f N j).hom τ').symm
  have h1 : gmap (pq (g ≫ f) N j).inv (psec ((Scheme.Modules.pullback (g ≫ f)).obj N)
        (resAlong f g L m s) j) =
      gmap ((Scheme.Modules.pullbackComp g f).hom.app (pobj N j))
        (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj (pobj N j))) τ') := by
    have a1 : gmap (pmap ((Scheme.Modules.pullbackComp g f).hom.app N) j)
        (psec ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj N))
          (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj N)) s) j) =
        psec ((Scheme.Modules.pullback (g ≫ f)).obj N)
          (gmap ((Scheme.Modules.pullbackComp g f).hom.app N)
            (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj N)) s)) j :=
      gmap_psec ((Scheme.Modules.pullbackComp g f).hom.app N)
        (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj N)) s) j
    have a2 := pq_psec g ((Scheme.Modules.pullback f).obj N) s j
    have a3 := pq_comp g f N j
    rw [h0, ← a1, ← a2, hp]
    have a4 : ∀ z, gmap (pmap ((Scheme.Modules.pullbackComp g f).hom.app N) j)
        (gmap (pq g ((Scheme.Modules.pullback f).obj N) j).hom
          (gmap ((Scheme.Modules.pullback g).map (pq f N j).hom) z)) =
        gmap ((Scheme.Modules.pullbackComp g f).hom.app (pobj N j) ≫ (pq (g ≫ f) N j).hom) z := by
      intro z
      rw [a3]
      rfl
    rw [a4, gmap_comp, gmap_hom_inv]
  have hn := (Scheme.Modules.pullbackComp g f).hom.naturality (Φ L m j).hom
  have h2 : resAlong f g L (m * (j + 1)) (Pp L m j f s) =
      gmap ((Scheme.Modules.pullbackComp g f).hom.app (tensorPowModule X L ((m * (j + 1) : ℕ) : ℤ)))
        (gmap ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (Φ L m j).hom))
          (ConcreteCategory.hom (pullbackGlobalSections g ((Scheme.Modules.pullback f).obj (pobj N j))) τ')) := by
    refine congrArg (gmap _) ?_
    exact (Stacks.Chow.SectionZeroScheme.pullback_map_app_pullbackGlobalSections g
      ((Scheme.Modules.pullback f).map (Φ L m j).hom) τ').symm
  unfold Pp
  rw [h1]
  refine Eq.trans ?_ h2.symm
  rw [← gmap_comp, ← gmap_comp]
  exact congrArg (fun m => gmap m _) hn.symm

theorem nv_Pp {T : Scheme.{u}} (ι : T ⟶ X) (s : SecAlong ι L m) :
    Stacks.Ample.nonvanishingLocus _ (Pp L m j ι s) = Stacks.Ample.nonvanishingLocus _ s := by
  unfold Pp
  refine (nonvanishingLocus_congr ((Scheme.Modules.pullback ι).mapIso (Φ L m j)) _).trans ?_
  refine (nonvanishingLocus_congr (pq ι (tensorPowModule X L (m : ℤ)) j).symm _).trans ?_
  exact nv_psec _ s j

end Main

end KLOS.Link.Lift.Pow
end
