module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5DenseCone
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleFinitePresentation

set_option maxSynthPendingDepth 3

/-!
# Descent of the trivialisation to a stage `p⁻¹ D(g)` (EGA IV 8.5.2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Neron.Spec.R2.Dense

variable {S : Scheme.{u}} [IsIntegral S] {V : S.Opens} {Y : Scheme.{u}} {p : Y ⟶ S}

open RingedSpaceModuleAdjunction in
/-- Triviality of `L` on the generic fibre implies triviality on some `p⁻¹ D(g)`. -/
theorem exists_stage_trivial [Nonempty V] (hV : IsAffineOpen V) 
    [QuasiSeparated p] [QuasiCompact p] {K : Type u} [Field K]
    (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
      η = e.hom ≫ S.fromSpecResidueField (genericPoint S))
    (L : Y.Modules) (hL : L.IsFinitePresentation)
    (e : (Scheme.Modules.pullback (pullback.fst p η)).obj L ≅
      SheafOfModules.unit (structureSheafRing (pullback p η).toRingedSpace)) :
    ∃ g : Idx V, Nonempty ((Scheme.Modules.pullback (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen g.1))).obj L ≅
      SheafOfModules.unit (structureSheafRing (p ⁻¹ᵁ S.basicOpen g.1).toScheme.toRingedSpace)) := by
  classical
  let j₀ : Idx V := ⟨1, one_ne_zero⟩
  have hcone := isLimit_cone (V := V) (p := p) hV η hη
  haveI : ∀ {a b : Idx V} (h : a ⟶ b), IsAffineHom ((G V p).map h) := fun h => isAffineHom_G hV h
  haveI : ∀ a : Idx V, CompactSpace ((G V p).obj a) := fun a => (compact_quasiSeparated_G hV a).1
  haveI : ∀ a : Idx V, QuasiSeparatedSpace ((G V p).obj a) :=
    fun a => (compact_quasiSeparated_G hV a).2
  let ι₀ : (G V p).obj j₀ ⟶ Y := Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j₀.1)
  let π₀ : (cone (V := V) (p := p) η hη).pt ⟶ (G V p).obj j₀ := (cone η hη).π.app j₀
  have hπ : π₀ ≫ ι₀ = pullback.fst p η := leg_ι η hη j₀
  let A : ((G V p).obj j₀).Modules :=
    SheafOfModules.unit (structureSheafRing ((G V p).obj j₀).toRingedSpace)
  let Bm : ((G V p).obj j₀).Modules := (Scheme.Modules.pullback ι₀).obj L
  haveI hB : Bm.IsFinitePresentation := Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback ι₀ L
  haveI hA : A.IsFinitePresentation := inferInstance
  let c1 : (Scheme.Modules.pullback (pullback.fst p η)).obj L ≅
      (Scheme.Modules.pullback (π₀ ≫ ι₀)).obj L := eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj L) hπ.symm)
  let c2 : (Scheme.Modules.pullback (π₀ ≫ ι₀)).obj L ≅
      (Scheme.Modules.pullback π₀).obj ((Scheme.Modules.pullback ι₀).obj L) :=
    (RingedSpaceModuleAdjunction.modulePullbackComp π₀.toLRSHom.toShHom ι₀.toLRSHom.toShHom).app L
  let N : (Scheme.Modules.pullback π₀).obj A ≅ (Scheme.Modules.pullback π₀).obj Bm :=
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π₀.toLRSHom.toShHom) ≪≫ e.symm ≪≫ c1 ≪≫ c2
  obtain ⟨j, ee, mm, -⟩ := exists_stage_isIso_pullback_map (G V p) (cone η hη) hcone j₀ A Bm hA hB N
  refine ⟨j, ⟨?_⟩⟩
  have hι : (G V p).map ee ≫ ι₀ = Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j.1) :=
    Scheme.homOfLE_ι Y (Scheme.Hom.preimage_mono p (leOfHom ee))
  let d1 : (Scheme.Modules.pullback (Scheme.Opens.ι (p ⁻¹ᵁ S.basicOpen j.1))).obj L ≅
      (Scheme.Modules.pullback ((G V p).map ee ≫ ι₀)).obj L := eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj L) hι.symm)
  let d2 : (Scheme.Modules.pullback ((G V p).map ee ≫ ι₀)).obj L ≅
      (Scheme.Modules.pullback ((G V p).map ee)).obj ((Scheme.Modules.pullback ι₀).obj L) :=
    (RingedSpaceModuleAdjunction.modulePullbackComp ((G V p).map ee).toLRSHom.toShHom
      ι₀.toLRSHom.toShHom).app L
  exact d1 ≪≫ d2 ≪≫ mm.symm ≪≫
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso ((G V p).map ee).toLRSHom.toShHom)

end KLOS.Neron.Spec.R2.Dense
