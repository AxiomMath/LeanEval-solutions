module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSectionKoszul.ZeroSection

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C: local frames
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u

namespace KLOS.Lsim.Dense

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  {c : ℕ} (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

variable {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
  [IsClosedImmersion ι]




namespace KFrame

open Stacks.AlgebraicGeometry.ReflexiveModules in
/-- Dual basis data for all the `A^{m'_j}` over one affine open. -/
abbrev DB (W : X.affineOpens) := ∀ j : Fin c, Stacks.SheafOfModules.DualBasisOne X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property (tpow X A (m' j)) (W : X.Opens)

open Stacks.AlgebraicGeometry.ReflexiveModules in
/-- A common affine open around `x` carrying dual bases of all `A^{m'_j}`. -/
theorem exists_common_frame (x : X) :
    ∃ (W : X.affineOpens) (_ : x ∈ (W : X.Opens)), Nonempty (DB A m' W) := by
  classical
  have h : ∀ j : Fin c, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Stacks.SheafOfModules.DualBasisOne
      X.sheaf.obj (structureSheafRing X.toRingedSpace).property (tpow X A (m' j)) V) :=
    fun j => exists_dualBasisOne_of_isInvertible (tpow X A (m' j)) x
  choose V hxV bV using h
  let U : X.Opens := ⟨⋂ j, (V j : Set X), isOpen_iInter_of_finite fun j => (V j).isOpen⟩
  have hxU : x ∈ U := Set.mem_iInter.2 hxV
  obtain ⟨-, ⟨W, hW, rfl⟩, hxW, hWle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have hle : ∀ j, W ≤ V j := fun j y hy => by
    have : y ∈ U := hWle hy
    exact Set.mem_iInter.1 this j
  exact ⟨⟨W, hW⟩, hxW, ⟨fun j => (bV j).some.restrict (homOfLE (hle j))⟩⟩

open Stacks.AlgebraicGeometry.ReflexiveModules in
/-- The coordinate `g_j = ev_{s'_j}(λ_j)` of `s'_j` on `W`. -/
def gco {W : X.affineOpens} (b : DB A m' W) (j : Fin c) : Γ(X, (W : X.Opens)) :=
  evalAt (tpow X A (m' j)) (dualBasisCoord (tpow X A (m' j)) (b j))
    ((tpow X A (m' j)).presheaf.map (homOfLE (le_top : (W : X.Opens) ≤ ⊤)).op (s' j))

theorem ker_eq_span {W : X.affineOpens} (b : DB A m' W) (hker : ι.ker = ciIdeal A m' s') :
    RingHom.ker (ι.app (W : X.Opens)).hom = Ideal.span (Set.range (gco A m' s' b)) := by
  rw [← Scheme.Hom.ker_apply, hker, ciIdeal, Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  have hj : ∀ j, (Stacks.Divisors.zeroScheme X (tpow X A (m' j)) (s' j)).ideal W =
      Ideal.span {gco A m' s' b j} := fun j =>
    zeroScheme_ideal_eq_span_evalAt (tpow X A (m' j)) (s' j) W (b j)
  simp_rw [hj]
  rw [← Ideal.span_iUnion]
  congr 1
  refine Set.ext fun y => ⟨fun hy => ?_, fun ⟨j, hj⟩ => Set.mem_iUnion.2 ⟨j, hj.symm⟩⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
  exact ⟨j, (Set.mem_singleton_iff.1 hj).symm⟩

/-- The evaluation functor `X.Modules ⥤ ModuleCat Γ(X, W)` sending a sheaf of modules `M` to its module of sections `M(W)` over the open `W`. -/
def Fev (W : X.Opens) : X.Modules ⥤ ModuleCat (X.ringCatSheaf.obj.obj (op W)) where
  obj M := M.val.obj (op W)
  map f := f.val.app (op W)
  map_id M := rfl
  map_comp f g := rfl

instance (W : X.Opens) : (Fev (X := X) W).Additive where
  map_add {M N f g} := by
    first
    | rfl
    | exact PresheafOfModules.add_app f.val g.val (op W)
    | (change (f.val + g.val).app (op W) = _; exact PresheafOfModules.add_app f.val g.val (op W))

open Stacks.AlgebraicGeometry.ReflexiveModules in
/-- The family of duals. -/
abbrev DualFam : Fin c → X.Modules := fun j => (dualSheaf (tpow X A (m' j)) : X.Modules)

theorem Fev_map_comp_apply (W : X.Opens) {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (x : M.val.obj (op W)) :
    ((Fev W).map (f ≫ g)).hom x = ((Fev W).map g).hom (((Fev W).map f).hom x) := rfl

theorem Fev_map_id_apply (W : X.Opens) (M : X.Modules) (x : M.val.obj (op W)) :
    ((Fev W).map (𝟙 M)).hom x = x := rfl

theorem Fev_sum_decomp (W : X.Opens) (t : (Fev W).obj (kE A m')) :
    ∑ j, ((Fev W).map (biproduct.ι (DualFam A m') j)).hom
      (((Fev W).map (biproduct.π (DualFam A m') j)).hom t) = t := by
  have h := congrArg (fun φ => ((Fev W).map φ).hom t) (biproduct.total (f := DualFam A m'))
  simp only [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, Fev_map_comp_apply,
    Fev_map_id_apply] at h
  exact h

theorem Fev_π_ι_self (W : X.Opens) (j : Fin c) (x : (DualFam A m' j).val.obj (op W)) :
    ((Fev W).map (biproduct.π (DualFam A m') j)).hom
      (((Fev W).map (biproduct.ι (DualFam A m') j)).hom x) = x := by
  have h := congrArg (fun φ : DualFam A m' j ⟶ DualFam A m' j => ((Fev W).map φ).hom x)
    (biproduct.ι_π_self (DualFam A m') j)
  simp only [Fev_map_comp_apply, Fev_map_id_apply] at h
  exact h

theorem Fev_π_ι_ne (W : X.Opens) {j k : Fin c} (hjk : j ≠ k) (x : (DualFam A m' j).val.obj (op W)) :
    ((Fev W).map (biproduct.π (DualFam A m') k)).hom
      (((Fev W).map (biproduct.ι (DualFam A m') j)).hom x) = 0 := by
  have h := congrArg (fun φ : DualFam A m' j ⟶ DualFam A m' k => ((Fev W).map φ).hom x)
    (biproduct.ι_π_ne (DualFam A m') hjk)
  simp only [Fev_map_comp_apply, Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact h

open Stacks.AlgebraicGeometry.ReflexiveModules in
/-- The `j`-th basis section `ι_j(λ_j)` of `Γ(ℰ, W)`. -/
def vsec {W : X.affineOpens} (b : DB A m' W) (j : Fin c) : (Fev (X := X) W).obj (kE A m') :=
  ((Fev (W : X.Opens)).map (biproduct.ι (DualFam A m') j)).hom
    (dualBasisCoord (tpow X A (m' j)) (b j))

open Stacks.AlgebraicGeometry.ReflexiveModules in
theorem π_vsec_self {W : X.affineOpens} (b : DB A m' W) (k : Fin c) :
    ((Fev (W : X.Opens)).map (biproduct.π (DualFam A m') k)).hom (vsec A m' b k) =
      dualBasisCoord (tpow X A (m' k)) (b k) :=
  Fev_π_ι_self A m' _ k _

open Stacks.AlgebraicGeometry.ReflexiveModules in
theorem π_vsec_ne {W : X.affineOpens} (b : DB A m' W) {j k : Fin c} (h : j ≠ k) :
    ((Fev (W : X.Opens)).map (biproduct.π (DualFam A m') k)).hom (vsec A m' b j) = 0 :=
  Fev_π_ι_ne A m' _ h _

open Stacks.AlgebraicGeometry.ReflexiveModules in
theorem vsec_basis {W : X.affineOpens} (b : DB A m' W) :
    ∃ B : Module.Basis (Fin c) (X.ringCatSheaf.obj.obj (op (W : X.Opens)))
      ((Fev (X := X) (W : X.Opens)).obj (kE A m')), ∀ j, B j = vsec A m' b j := by
  classical
  refine ⟨Module.Basis.mk (v := vsec A m' b) ?_ ?_, fun j => Module.Basis.mk_apply _ _ j⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha k
    have h1 := congrArg (((Fev (W : X.Opens)).map (biproduct.π (DualFam A m') k)).hom) ha
    rw [map_sum, map_zero, Finset.sum_eq_single k] at h1
    · rw [LinearMap.map_smul, π_vsec_self] at h1
      obtain ⟨ak, hak⟩ : ∃ r : Γ(X, (W : X.Opens)), r = a k := ⟨_, rfl⟩
      have h1' : ak • dualBasisCoord (tpow X A (m' k)) (b k) = 0 := by rw [hak]; exact h1
      have h2 : evalAt (tpow X A (m' k)) (ak •
          dualBasisCoord (tpow X A (m' k)) (b k))
        (dualBasisSection (tpow X A (m' k)) (b k)) = 0 := by
        rw [h1']
        have := evalAt_smul (tpow X A (m' k)) (0 : Γ(X, (W : X.Opens)))
          (0 : Γ(dualSheaf (tpow X A (m' k)), (W : X.Opens)))
          (dualBasisSection (tpow X A (m' k)) (b k))
        rwa [zero_smul, zero_smul] at this
      rw [evalAt_smul, evalAt_dualBasisSection, smul_eq_mul, mul_one] at h2
      rw [← hak]; exact h2
    · intro j _ hj
      rw [LinearMap.map_smul, π_vsec_ne A m' b hj]
      exact smul_zero _
    · exact fun h => absurd (Finset.mem_univ k) h
  · intro t _
    rw [← Fev_sum_decomp A m' (W : X.Opens) t]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨r, hr⟩ : ∃ r : Γ(X, (W : X.Opens)), r • dualBasisCoord (tpow X A (m' j)) (b j) =
        ((Fev (W : X.Opens)).map (biproduct.π (DualFam A m') j)).hom t :=
      ⟨_, smul_dualBasisCoord (b j) _⟩
    have hr' : ((Fev (W : X.Opens)).map (biproduct.π (DualFam A m') j)).hom t =
        r • dualBasisCoord (tpow X A (m' j)) (b j) := hr.symm
    rw [hr']
    obtain ⟨r', hr''⟩ : ∃ r' : X.ringCatSheaf.obj.obj (op (W : X.Opens)), r' = r := ⟨_, rfl⟩
    have e1 : ((Fev (W : X.Opens)).map (biproduct.ι (DualFam A m') j)).hom
        (r • dualBasisCoord (tpow X A (m' j)) (b j)) = r' • vsec A m' b j := by
      rw [hr'']
      exact LinearMap.map_smul _ _ _
    refine Eq.mpr (congrArg (· ∈ Submodule.span (X.ringCatSheaf.obj.obj (op (W : X.Opens)))
      (Set.range (vsec A m' b))) e1) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

open Stacks.AlgebraicGeometry.ReflexiveModules in
theorem unitDualApp_vsec {W : X.affineOpens} (b : DB A m' W) (j : Fin c) :
    SheafOfModules.unitDualApp (kφ A m' s') (op (W : X.Opens)) (vsec A m' b j) =
      gco A m' s' b j := by
  have h := congrArg (fun φ : DualFam A m' j ⟶ SheafOfModules.unit X.ringCatSheaf =>
    ((Fev (W : X.Opens)).map φ).hom (dualBasisCoord (tpow X A (m' j)) (b j)))
    (biproduct.ι_desc (fun j => dualEvalHom (tpow X A (m' j)) (s' j)) j)
  exact h

theorem exists_basis (x : X) {W : X.affineOpens} (hx : x ∈ (W : X.Opens)) (b : DB A m' W) :
    ∃ (b' : Module.Basis (Fin c) ↑(TopCat.Presheaf.stalk X.sheaf.obj x)
        ↑(TopCat.Presheaf.stalk (kE A m').val.presheaf x)),
      ∀ j, koszulStalkDual (kφ A m' s') x (b' j) = X.presheaf.germ W x hx (gco A m' s' b j) := by
  obtain ⟨B, hB⟩ := vsec_basis A m' b
  obtain ⟨b', hb'⟩ := Stacks.ProjectiveCompletion.exists_basis_stalk_germ (kE A m') W.2 hx B
  refine ⟨b', fun j => ?_⟩
  have h1 := koszulStalkDual_germ (kφ A m' s') x (W : X.Opens) hx (vsec A m' b j)
  have h2 := congrArg (koszulStalkDual (kφ A m' s') x) (hb' j)
  have h3 := congrArg (fun v : (Fev (W : X.Opens)).obj (kE A m') => koszulStalkDual (kφ A m' s') x
    ((TopCat.Presheaf.germ (kE A m').val.presheaf (W : X.Opens) x hx).hom v)) (hB j)
  refine h2.trans (h3.trans (h1.trans ?_))
  rw [unitDualApp_vsec]
  rfl

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ModuleStalk in
/-- The basis section does not vanish at any point of `W`. -/
theorem basisSection_notMem_maximalSmul {L : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (x : X) {W : X.affineOpens} (hx : x ∈ (W : X.Opens))
    (b : Stacks.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property L (W : X.Opens)) :
    (L.presheaf.germ (W : X.Opens) x hx).hom (dualBasisSection L b) ∉ maximalSmul L x := by
  obtain ⟨b', hb'⟩ := Stacks.ProjectiveCompletion.exists_basis_stalk_germ L W.2 hx
    ((Module.Basis.singleton (Fin 1) Γ(X, (W : X.Opens))).map (dualBasisOneCoordEquiv b).symm)
  have h0 : b' 0 = (L.presheaf.germ (W : X.Opens) x hx).hom (dualBasisSection L b) := by
    rw [hb', Module.Basis.map_apply, Module.Basis.singleton_apply]
    congr 1
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [dualBasisOneCoordEquiv_apply, evalAt_dualBasisSection]
  rw [← h0]
  intro h
  have key : ∀ z ∈ maximalSmul L x, b'.coord 0 z ∈ IsLocalRing.maximalIdeal
      (X.presheaf.stalk x) := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun r hr n _ => ?_) (fun a b ha hb => ?_)
    · rw [_root_.map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · rw [map_add]; exact Ideal.add_mem _ ha hb
  have := key _ h
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at this
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ModuleStalk in
theorem isUnit_iff (x : X) {W : X.affineOpens} (hx : x ∈ (W : X.Opens)) (b : DB A m' W) (j : Fin c) :
    IsUnit (X.presheaf.germ W x hx (gco A m' s' b j)) ↔
        x ∈ Stacks.Ample.nonvanishingLocus (tpow X A (m' j)) (s' j) := by
  have hs : (tpow X A (m' j)).presheaf.map (homOfLE (le_top : (W : X.Opens) ≤ ⊤)).op (s' j) =
      gco A m' s' b j • dualBasisSection (tpow X A (m' j)) (b j) :=
    (smul_dualBasisSection (b j) _).symm
  rw [Stacks.Ample.mem_nonvanishingLocus_iff,
    ← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : (W : X.Opens) ≤ ⊤))
      (tpow X A (m' j)).presheaf x hx (s' j), hs, Stacks.ModuleStalk.germ_smul, smul_mem_maximalSmul_iff, not_or,
    not_not]
  exact (and_iff_left (basisSection_notMem_maximalSmul x hx (b j))).symm

end KFrame

open KFrame in
/-- **Leaf C (local frames of `ℰ` and of the ideal of `Zs`).**  Around every point `x` there are an
affine open `W ∋ x` trivializing every `A^{m'_j}`, the functions `g_j = ev_{s'_j}(λ_j)` (`λ_j` the
dual generator on `W`) generating `ker ι^♯` over `W` (because `ι.ker = ⨆_j Z(s'_j)` and
`Z(s'_j)` has ideal `(g_j)` over `W`), and the basis `b_j = λ_j` of the stalk `ℰ_x`
with `ψ_x(b_j) = germ g_j`; moreover `germ g_j` is a unit iff `s'_j` does not vanish at `x`. -/
theorem kE_frame (hker : ι.ker = ciIdeal A m' s') (x : X) :
    ∃ (W : X.Opens) (_ : IsAffineOpen W) (hxW : x ∈ W) (g : Fin c → Γ(X, W))
      (b : Module.Basis (Fin c) ↑(TopCat.Presheaf.stalk X.sheaf.obj x)
        ↑(TopCat.Presheaf.stalk (kE A m').val.presheaf x)),
      RingHom.ker (ι.app W).hom = Ideal.span (Set.range g) ∧
      (∀ j, koszulStalkDual (kφ A m' s') x (b j) = X.presheaf.germ W x hxW (g j)) ∧
      (∀ j, IsUnit (X.presheaf.germ W x hxW (g j)) ↔
        x ∈ Stacks.Ample.nonvanishingLocus (tpow X A (m' j)) (s' j)) := by
  obtain ⟨W, hx, ⟨b⟩⟩ := exists_common_frame A m' x
  obtain ⟨b', hb'⟩ := exists_basis A m' s' x hx b
  exact ⟨W, W.2, hx, gco A m' s' b, b', ker_eq_span A m' s' ι b hker, hb', isUnit_iff A m' s' x hx b⟩

end KLOS.Lsim.Dense
end
