module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.FiniteEtaleTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModulesZModTorsion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.LocalAtTarget
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget
public import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.FiniteDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UniversallyBoundedFinite
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The unit `M → π_* π⁻¹ M` has a retraction for a finite étale cover of invertible degree

For `π : Y ⟶ X` finite étale of constant degree `d` and `M` a sheaf of `ℤ/n`-modules with `d`
invertible in `ℤ/n`, the adjunction unit `M ⟶ π_* π⁻¹ M` has a retraction (`d⁻¹ · trace`).  The
trace is `Stacks.EtaleCohomology.finiteEtaleTrace` on the underlying abelian sheaves; forgetting
the module structure is fully faithful for `ℤ/n`-modules.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft

/-- The additive form of the retraction: on underlying abelian sheaves, `U(unit) ≫ t = d`. -/
theorem exists_trace_forget_unit {X Y : Scheme.{u}} (π : Y ⟶ X) [IsFinite π] [Etale π] (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π d] (n : ℕ)
    (M : EtaleModules.{u, 0} (ZMod n) X) :
    ∃ t : (etaleModuleForgetAb.{u, 0} (ZMod n) X).obj
        ((etaleModuleDirectImage.{u, 0} (ZMod n) π).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod n) π).obj M)) ⟶
        (etaleModuleForgetAb.{u, 0} (ZMod n) X).obj M,
      (etaleModuleForgetAb.{u, 0} (ZMod n) X).map
        ((etaleModuleInverseImageAdj.{u, 0} (ZMod n) π).unit.app M) ≫ t =
        d • 𝟙 ((etaleModuleForgetAb.{u, 0} (ZMod n) X).obj M) := by
  let F := etaleModuleForgetAb.{u, 0} (ZMod n) X
  let A := etaleAbelianInverseImageDirectImageAdj.{u, 0} π
  let B := etaleRestrictionAbelianDirectImageAdj.{u, 0} π
  let G := F.obj M
  let t0 := (etaleAbelianDirectImage.{u, 0} π).map ((A.leftAdjointUniq B).hom.app G) ≫
    finiteEtaleTrace π G
  have key : A.unit.app G ≫ t0 = d • 𝟙 G :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ finiteEtaleTrace π G)
      (Adjunction.unit_leftAdjointUniq_hom_app A B G)).trans (unit_comp_finiteEtaleTrace π G))
  let I := etaleModuleUnderlyingAbelianInverseImageIso (ZMod n) π
  refine ⟨(etaleAbelianDirectImage.{u, 0} π).map (I.inv.app M) ≫ t0, ?_⟩
  have hu := etaleModuleUnderlyingAbelianInverseImageIso_unit' (ZMod n) π M
  have h2 : (etaleAbelianDirectImage.{u, 0} π).map (I.hom.app M) ≫
      (etaleAbelianDirectImage.{u, 0} π).map (I.inv.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [hu]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (A.unit.app G ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ t0) h2).trans (Category.id_comp _)))).trans key

/-- **Method of the trace for `ℤ/n`-modules**: for a finite étale `π` of constant degree `d`
with `d` invertible in `ℤ/n`, the adjunction unit `M ⟶ π_* π⁻¹ M` has a retraction. -/
theorem exists_retraction_unit_of_isFiniteLocallyFreeOfRank {X Y : Scheme.{u}} (π : Y ⟶ X)
    [IsFinite π] [Etale π] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π d] (n : ℕ)
    [NeZero n] (hdpos : 0 < d) (hd : IsUnit (d : ZMod n)) (M : EtaleModules.{u, 0} (ZMod n) X) :
    ∃ ρ : (etaleModuleDirectImage.{u, 0} (ZMod n) π).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod n) π).obj M) ⟶ M,
      (etaleModuleInverseImageAdj.{u, 0} (ZMod n) π).unit.app M ≫ ρ = 𝟙 M := by
  obtain ⟨t, ht⟩ := exists_trace_forget_unit π d n M
  let F := etaleModuleForgetAb.{u, 0} (ZMod n) X
  haveI : F.Faithful := (etaleModuleForgetAbZModFullyFaithful n X).faithful
  let ρ0 := (etaleModuleForgetAbZModFullyFaithful n X).preimage t
  have h0 : (etaleModuleInverseImageAdj.{u, 0} (ZMod n) π).unit.app M ≫ ρ0 = d • 𝟙 M := by
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_nsmul]
    erw [F.map_id]
    exact (congrArg (F.map ((etaleModuleInverseImageAdj.{u, 0} (ZMod n) π).unit.app M) ≫ ·)
      ((etaleModuleForgetAbZModFullyFaithful n X).map_preimage t)).trans ht
  have hn : n • 𝟙 M = 0 := by
    apply F.map_injective
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact nsmul_id_forgetZMod_eq_zero n X M
  let m : ℕ := ((hd.unit⁻¹ : (ZMod n)ˣ) : ZMod n).val + n
  have hm : ((d * m : ℕ) : ZMod n) = 1 := by
    have : ((m : ℕ) : ZMod n) = ((hd.unit⁻¹ : (ZMod n)ˣ) : ZMod n) := by
      simp [m]
    push_cast
    rw [this]
    have h := hd.unit.mul_inv
    rw [IsUnit.unit_spec] at h
    exact h
  have hm1 : 1 ≤ d * m := Nat.mul_pos hdpos (by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hm1).1
    ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [hm]; simp)).symm
  have hdm : d * m = 1 + n * q := by omega
  refine ⟨ρ0 ≫ (m • 𝟙 M), ?_⟩
  rw [← Category.assoc, h0]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
  erw [Category.comp_id]
  rw [smul_smul, mul_comm, hdm, add_smul, one_smul, mul_smul, smul_comm n q, hn, smul_zero, add_zero]


/-- The Kummer double cover `Y² = G` of `Spec A` is finite locally free of rank `2`. -/
theorem isFiniteLocallyFreeOfRank_quadraticCoverHom {A : Type u} [CommRing A] (G : A) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (ChowlaDraft.QuadraticCover.coverHom G) 2 := by
  refine (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module _ _ 2).2 ?_
  refine Module.IsFiniteLocallyFreeOfRank.of_basis' ?_
  by_cases hA : Nontrivial A
  · have hd : (ChowlaDraft.QuadraticCover.poly G).natDegree = 2 := by
      unfold ChowlaDraft.QuadraticCover.poly
      exact Polynomial.natDegree_X_pow_sub_C
    exact (AdjoinRoot.powerBasis' (ChowlaDraft.QuadraticCover.monic_poly G)).basis.reindex
      (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hd]))
  · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.1 hA
    haveI : Subsingleton (ChowlaDraft.QuadraticCover.Ring G) :=
      (algebraMap A (ChowlaDraft.QuadraticCover.Ring G)).codomain_trivial
    exact Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _)

end ChowlaDraft
