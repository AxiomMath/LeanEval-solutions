module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmEV1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmEV3
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf
public import StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitComparisonSection

set_option maxSynthPendingDepth 3

/-!
# The pullback of the graded ring of sections along a rational point (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.EV

universe u

open KLOS.MordellWeil.Height.EmbedMult
open KLOS.MordellWeil.Height.Asm (coordAt)

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

variable {L : Type u} [Field L] {X : Scheme.{u}} (z : SpecL L ⟶ X)

/-- The pullback functor along `z`. -/
abbrev Gz : MC X ⥤ MC (SpecL L) :=
  Stacks.RingedSpace.pullbackFunctor z.toLRSHom.toShHom

instance : (Gz z).Additive := RingedSpaceModuleAdjunction.modulePullback_additive _

instance : (Gz z).Monoidal := Stacks.PullbackMonoidalSheaf.pullbackMonoidal z.toLRSHom.toShHom

variable (ℒ : X.Modules) [Stacks.Ample.IsInvertibleModule X ℒ]

/-- The pulled back power system. -/
@[implicit_reducible]
def Qz : Stacks.Monoidal.PowerSystem (MC (SpecL L)) :=
  mapPS (PS ℒ) (Gz z)

example (a b : ℕ) (s : Sec ℒ a) (t : Sec ℒ b) :
    pbSec (Gz z) (smul ℒ s t) = (Qz z ℒ).sectionMul (pbSec (Gz z) s) (pbSec (Gz z) t) :=
  pbSec_sectionMul (PS ℒ) (Gz z) s t

section Coef

variable {Y : Scheme.{u}}

theorem sc_comp (b b' : 𝟙_ (MC Y) ⟶ 𝟙_ (MC Y)) : sc (b ≫ b') = sc b * sc b' := by
  unfold sc
  rw [EE_comp]
  exact app_eq_mul (EE (𝟙_ (MC Y)) b) b'

theorem sc_add (b b' : 𝟙_ (MC Y) ⟶ 𝟙_ (MC Y)) : sc (b + b') = sc b + sc b' := map_add _ _ _

theorem sc_id : sc (𝟙 (𝟙_ (MC Y))) = 1 := by
  rw [← scal_one, sc_scal]

theorem scal_comp (r r' : Gam Y) : scal r ≫ scal r' = scal (r * r') := (scal_mul r r').symm

theorem eq_scal_sc (b : 𝟙_ (MC Y) ⟶ 𝟙_ (MC Y)) : b = scal (sc b) := by
  exact ((EE (𝟙_ (MC Y))).symm_apply_apply b).symm

/-- The coefficient of a section with respect to an invertible section `g`. -/
def coefR {F : MC Y} (g : 𝟙_ (MC Y) ⟶ F) [IsIso g] (x : 𝟙_ (MC Y) ⟶ F) : Gam Y :=
  sc (x ≫ inv g)

theorem eq_scal_coefR {F : MC Y} (g : 𝟙_ (MC Y) ⟶ F) [IsIso g] (x : 𝟙_ (MC Y) ⟶ F) :
    x = scal (coefR g x) ≫ g := by
  rw [coefR, ← eq_scal_sc]
  simp

theorem coefR_scal_comp {F : MC Y} (g : 𝟙_ (MC Y) ⟶ F) [IsIso g] (r : Gam Y) :
    coefR g (scal r ≫ g) = r := by
  simp [coefR, sc_scal]

theorem coefR_add {F : MC Y} (g : 𝟙_ (MC Y) ⟶ F) [IsIso g] (x x' : 𝟙_ (MC Y) ⟶ F) :
    coefR g (x + x') = coefR g x + coefR g x' := by
  simp [coefR, sc_add, Preadditive.add_comp]

theorem coefR_sectionMul (Q : Stacks.Monoidal.PowerSystem (MC Y)) (g1 : 𝟙_ (MC Y) ⟶ Q.obj 1)
    [IsIso g1] {n m : ℕ} (x : 𝟙_ (MC Y) ⟶ Q.obj n) (y : 𝟙_ (MC Y) ⟶ Q.obj m) :
    coefR (gseq Q g1 (n + m)) (Q.sectionMul x y) =
      coefR (gseq Q g1 n) x * coefR (gseq Q g1 m) y := by
  conv_lhs => rw [eq_scal_coefR (gseq Q g1 n) x, eq_scal_coefR (gseq Q g1 m) y]
  rw [sectionMul_comp, sectionMul_gseq, ← Category.assoc, scal_comp, coefR_scal_comp]

theorem coefR_self {F : MC Y} (g : 𝟙_ (MC Y) ⟶ F) [IsIso g] : coefR g g = 1 := by
  simp [coefR, sc_id]

theorem sc_conj (l m : 𝟙_ (MC Y) ⟶ 𝟙_ (MC Y)) [IsIso l] : sc (l ≫ m ≫ inv l) = sc m := by
  rw [sc_comp, sc_comp]
  have h : sc l * sc (inv l) = 1 := by rw [← sc_comp, IsIso.hom_inv_id, sc_id]
  calc sc l * (sc m * sc (inv l)) = sc m * (sc l * sc (inv l)) := by ring
    _ = sc m := by rw [h, mul_one]

end Coef

section Star

/-- The canonical comparison `z^* 𝒪_X ≅ 𝒪_{Spec L}`. -/
def νz : (Gz z).obj (𝟙_ (MC X)) ≅ 𝟙_ (MC (SpecL L)) :=
  Stacks.PullbackAlgebra.pullbackUnitIso z.toLRSHom.toShHom

theorem star {M : MC X} {N : MC (SpecL L)} (x : 𝟙_ (MC X) ⟶ M) (θ : (Gz z).obj M ⟶ N) :
    EE N ((νz z).inv ≫ (Gz z).map x ≫ θ) =
      Scheme.Modules.Hom.app θ ⊤ (pullbackGlobalSections z M (EE M x)) :=
  by
  have h := Stacks.PullbackUnitComparisonSection.unitHomEquiv_eval_comp z M N (M.unitHomEquiv x) θ
  have e1 : (SheafOfModules.unitHomEquiv M).symm ((SheafOfModules.unitHomEquiv M) x) = x :=
    (SheafOfModules.unitHomEquiv M).symm_apply_apply x
  erw [e1] at h
  exact h

/-- The unit comparison of the monoidal functor `z^*`. -/
def εz : 𝟙_ (MC (SpecL L)) ⟶ (Gz z).obj (𝟙_ (MC X)) := Functor.LaxMonoidal.ε (Gz z)

instance : IsIso (εz z) := by unfold εz; infer_instance

/-- The ratio of the two comparisons of the units, an automorphism of `𝟙`. -/
def lam : 𝟙_ (MC (SpecL L)) ⟶ 𝟙_ (MC (SpecL L)) := εz z ≫ (νz z).hom

instance : IsIso (lam z) := by unfold lam; infer_instance

theorem εz_eq : εz z = lam z ≫ (νz z).inv := by simp [lam]

theorem pbSec_add' {M : MC X} (u u' : 𝟙_ (MC X) ⟶ M) :
    pbSec (Gz z) (u + u') = pbSec (Gz z) u + pbSec (Gz z) u' := by
  simp [pbSec, Functor.map_add, Preadditive.comp_add]

end Star

/-- The identification `L ≃ Γ(Spec L, 𝒪)` at the spelling `Gam`. -/
def ιGam : L ≃+* Gam (SpecL L) := ιG L

section Main

variable (g1 : 𝟙_ (MC (SpecL L)) ⟶ (Gz z).obj ((PS ℒ).obj 1)) [IsIso g1]

/-- The coefficient of the pullback of a section of `ℒ^n` with respect to the `n`th power of `g1`. -/
def evn (n : ℕ) (u : Sec ℒ n) : L :=
  (ιGam (L := L)).symm (coefR (gseq (Qz z ℒ) g1 n) (pbSec (Gz z) u))

theorem evn_add (n : ℕ) (u u' : Sec ℒ n) : evn z ℒ g1 n (u + u') = evn z ℒ g1 n u + evn z ℒ g1 n u' := by
  unfold evn
  rw [pbSec_add', coefR_add, map_add]

theorem evn_mul (a b : ℕ) (u : Sec ℒ a) (w : Sec ℒ b) :
    evn z ℒ g1 (a + b) (smul ℒ u w) = evn z ℒ g1 a u * evn z ℒ g1 b w := by
  unfold evn
  rw [show pbSec (Gz z) (smul ℒ u w) = (Qz z ℒ).sectionMul (pbSec (Gz z) u) (pbSec (Gz z) w) from
    pbSec_sectionMul (PS ℒ) (Gz z) u w, coefR_sectionMul, map_mul]

theorem evn_one : evn z ℒ g1 0 (one0 ℒ) = 1 := by
  unfold evn
  rw [show pbSec (Gz z) (one0 ℒ) = gseq (Qz z ℒ) g1 0 from pbSec_sectionOne (PS ℒ) (Gz z),
    coefR_self, map_one]

theorem sharp_top (a : Gam X) : Stacks.RingedSpace.sharp z.toLRSHom.toShHom (op ⊤) a =
    (z.appTop).hom a := rfl

theorem sc_unit_conj (a : Gam X) :
    sc ((νz z).inv ≫ (Gz z).map (scal a) ≫ (νz z).hom) = (z.appTop).hom a := by
  unfold sc
  rw [star z (scal a) (νz z).hom]
  have h1 : EE (𝟙_ (MC X)) (scal a) = a := sc_scal a
  rw [h1]
  exact (congrArg (fun y => Scheme.Modules.Hom.app (νz z).hom ⊤ y)
    (Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackUnit z (𝟙_ (MC X)) a)).trans
    (Stacks.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit z.toLRSHom.toShHom (op ⊤) a)

theorem evn_sc0 (a : Gam X) :
    evn z ℒ g1 0 (sc0 ℒ a) = (ιGam (L := L)).symm ((z.appTop).hom a) := by
  unfold evn
  have h0 : gseq (Qz z ℒ) g1 0 = εz z ≫ (Gz z).map (one0 ℒ) :=
    pbSec_sectionOne (PS ℒ) (Gz z)
  have h1 : pbSec (Gz z) (sc0 ℒ a) = (lam z ≫ ((νz z).inv ≫ (Gz z).map (scal a) ≫ (νz z).hom) ≫
      inv (lam z)) ≫ gseq (Qz z ℒ) g1 0 := by
    rw [h0]
    show pbSec (Gz z) (scal a ≫ one0 ℒ) = _
    rw [pbSec_comp]
    unfold pbSec
    change (εz z ≫ (Gz z).map (scal a)) ≫ (Gz z).map (one0 ℒ) = _
    rw [εz_eq]
    simp
  rw [h1, coefR]
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, sc_conj, sc_unit_conj]

theorem evn_alpha {f : X ⟶ Spec (.of L)} (hz : z ≫ f = 𝟙 _) (r : L) :
    evn z ℒ g1 0 (sc0 ℒ (Stacks.Bertini.baseRingHom L f r)) = r := by
  refine (evn_sc0 z ℒ g1 (Stacks.Bertini.baseRingHom L f r)).trans ?_
  have h : (z.appTop).hom (Stacks.Bertini.baseRingHom L f r) = ιGam (L := L) r := by
    have h1 : f.appTop ≫ z.appTop = 𝟙 _ := by
      have := congrArg Scheme.Hom.appTop hz
      simpa using this
    unfold Stacks.Bertini.baseRingHom ιGam ιG
    have h2 : ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫ f.appTop ≫ z.appTop).hom r =
        ((Scheme.ΓSpecIso (CommRingCat.of L)).inv).hom r := by rw [h1]; simp
    exact h2
  rw [h]
  simp

theorem pGS_nat {M N : X.Modules} (g : M ⟶ N) (x : Γ(M, ⊤)) :
    pullbackGlobalSections z N (Scheme.Modules.Hom.app g ⊤ x) =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback z).map g) ⊤ (pullbackGlobalSections z M x) := by
  have h : (⊤ : (SpecL L).Opens) ≤ z ⁻¹ᵁ (⊤ : X.Opens) := by simp
  rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom z N h,
    Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom z M h]
  exact Stacks.PullbackUnitSection.pullbackSectionHom_app z g ⊤ ⊤ h x

theorem coordAt_eq (n : ℕ)
    (φ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ (n : ℤ)) ≅ unitModule (SpecL L))
    (s : Γ(tensorPowModule X ℒ (n : ℤ), ⊤)) :
    coordAt z _ φ s = (ιGam (L := L)).symm (sc ((νz z).inv ≫ (Gz z).map (Phi ℒ n s) ≫
      ((Gz z).map (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X ℒ (n : ℤ)).hom ≫
        φ.hom))) := by
  let e := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X ℒ (n : ℤ)
  have h1 : s = Scheme.Modules.Hom.app e.hom ⊤ (EE (TP ℒ n) (Phi ℒ n s)) := by
    rw [EE_Phi]
    exact (AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app e s).symm
  have h2 : pullbackGlobalSections z (tensorPowModule X ℒ (n : ℤ)) s =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback z).map e.hom) ⊤
        (pullbackGlobalSections z (TP ℒ n) (EE (TP ℒ n) (Phi ℒ n s))) := by
    conv_lhs => rw [h1]
    exact pGS_nat z e.hom _
  unfold coordAt
  rw [h2]
  exact congrArg (ιGam (L := L)).symm
    (star z (Phi ℒ n s) ((Gz z).map e.hom ≫ φ.hom)).symm

theorem isUnit_sc {Y : Scheme.{u}} (l : 𝟙_ (MC Y) ⟶ 𝟙_ (MC Y)) [IsIso l] : IsUnit (sc l) :=
  ⟨⟨sc l, sc (inv l), by rw [← sc_comp, IsIso.hom_inv_id, sc_id],
    by rw [← sc_comp, IsIso.inv_hom_id, sc_id]⟩, rfl⟩

theorem evn_coord (n : ℕ)
    (φ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ (n : ℤ)) ≅ unitModule (SpecL L)) :
    ∃ κ : L, κ ≠ 0 ∧ ∀ s : Γ(tensorPowModule X ℒ (n : ℤ), ⊤),
      coordAt z _ φ s = κ * evn z ℒ g1 n (Phi ℒ n s) := by
  let e := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X ℒ (n : ℤ)
  let θi : (Gz z).obj ((PS ℒ).obj n) ≅ 𝟙_ (MC (SpecL L)) := (Gz z).mapIso e ≪≫ φ
  let θ : (Gz z).obj ((PS ℒ).obj n) ⟶ 𝟙_ (MC (SpecL L)) := θi.hom
  let gn := gseq (Qz z ℒ) g1 n
  haveI : IsIso (gn ≫ θ) := inferInstance
  refine ⟨(ιGam (L := L)).symm (sc (inv (lam z)) * sc (gn ≫ θ)), ?_, ?_⟩
  · have hu : IsUnit (sc (inv (lam z)) * sc (gn ≫ θ)) :=
      (isUnit_sc (inv (lam z))).mul (isUnit_sc (gn ≫ θ))
    exact (hu.map (ιGam (L := L)).symm).ne_zero
  · intro s
    rw [coordAt_eq]
    have hν : (νz z).inv ≫ (Gz z).map (Phi ℒ n s) = inv (lam z) ≫ pbSec (Gz z) (Phi ℒ n s) := by
      unfold pbSec
      change _ = inv (lam z) ≫ εz z ≫ _
      rw [εz_eq]
      simp
    have hpb := eq_scal_coefR gn (pbSec (Gz z) (Phi ℒ n s))
    have h3 : (νz z).inv ≫ (Gz z).map (Phi ℒ n s) ≫ θ =
        inv (lam z) ≫ scal (coefR gn (pbSec (Gz z) (Phi ℒ n s))) ≫ gn ≫ θ := by
      rw [← Category.assoc, hν, Category.assoc]
      conv_lhs => rw [hpb]
      simp
    show (ιGam (L := L)).symm (sc ((νz z).inv ≫ (Gz z).map (Phi ℒ n s) ≫ θ)) = _
    rw [h3, sc_comp, sc_comp, sc_scal]
    unfold evn
    rw [← map_mul]
    congr 1
    ring

end Main

open KLOS.MordellWeil.Height.Asm in
theorem nonempty_evalData {L : Type u} [Field L] {X : Scheme.{u}} (f : X ⟶ Spec (.of L))
    (ℒ : X.Modules) [IsInvertibleModule X ℒ] (z : SpecL L ⟶ X) (hz : z ≫ f = 𝟙 _) :
    Nonempty (EvalData f ℒ z) := by
  obtain ⟨φ⟩ := nonempty_iso_unit_pullback z (tensorPowModule X ℒ ((1 : ℕ) : ℤ))
  let θi : (Gz z).obj ((PS ℒ).obj 1) ≅ 𝟙_ (MC (SpecL L)) :=
    (Gz z).mapIso (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X ℒ ((1 : ℕ) : ℤ)) ≪≫ φ
  exact ⟨⟨evn z ℒ θi.inv, evn_add z ℒ θi.inv, evn_mul z ℒ θi.inv, evn_one z ℒ θi.inv,
    evn_alpha z ℒ θi.inv hz, evn_coord z ℒ θi.inv⟩⟩

end KLOS.MordellWeil.Height.EV

end
