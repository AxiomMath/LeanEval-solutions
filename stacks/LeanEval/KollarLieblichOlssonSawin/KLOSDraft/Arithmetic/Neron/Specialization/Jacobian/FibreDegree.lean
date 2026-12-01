module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeZero.FibreDegree
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeBaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Degree of a line bundle in a flat proper family

For a proper flat finitely presented family `f : X → S`, the fibrewise Euler characteristic of
a coherent module is computed on fibres and is locally constant on `S` for invertible
modules. Consequently the degree of a line bundle on a curve fibre, `χ(L_s) - χ(𝒪_s)`, is
locally constant, and compatible with pullback of Picard classes. Used for the degree-zero
part of the Picard group in the Lang–Néron descent (see BLUEPRINT-LangNeron.md).

## Main results
* `KLOS.Neron.Spec.finrank_cohomology_fibre` : cohomology dimensions over `k` agree with those
  of the fibre at the point.
* `KLOS.Neron.Spec.finsum_finrank_eq_fibreCoherent` : the Euler characteristic over `k` is the
  fibre Euler characteristic.
* `KLOS.Neron.Spec.fibreχ_invertible` : for invertible `M`, the fibre Euler characteristic is
  locally constant.
* `KLOS.Neron.Spec.ofSchemeDegree_pullback_eq` : degree of a pulled-back line bundle at a
  rational point equals `χ(L_s) - χ(𝒪_s)`.
* `KLOS.Neron.Spec.pullbackPicardHom_eq_schemePullbackClass` : the two pullback maps on
  Picard groups agree.
* `KLOS.Neron.Spec.isLocallyConstant_fibreχ_sub` : `s ↦ χ(L_s) - χ(𝒪_s)` is locally constant.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec

open ProperFlatFibreEulerCharacteristic

/-- `χ` of a module on a proper scheme over a field is its `χ` on the fibre over the point. -/
theorem finrank_cohomology_fibre {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [IsProper q] (M : Y.Modules) [M.IsQuasicoherent]
    (y : Spec (.of k)) (n : ℕ) :
    Module.finrank ((Spec (.of k)).residueField y)
      (cohomologyOverField ((Spec (.of k)).residueField y) (q.fiberToSpecResidueField y)
        ((Scheme.Modules.pullback (q.fiberι y)).obj M) n) =
    Module.finrank k (cohomologyOverField k q M n) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective.{u} ((Spec (.of k)).fromSpecResidueField y)
  letI : Algebra k ((Spec (.of k)).residueField y) := φ.hom.toAlgebra
  have hp : IsPullback (q.fiberι y) (q.fiberToSpecResidueField y) q (Spec.map φ) := by
    rw [hφ]; exact IsPullback.of_hasPullback _ _
  exact finrank_cohomologyOverField_baseChange_field k ((Spec (.of k)).residueField y)
    (q.fiberι y) (q.fiberToSpecResidueField y) q hp M n

open Stacks.AlgebraicGeometry.CoherentTFAE (isQuasicoherent_isFiniteType_of_isFinitePresentation)

/-- The alternating sum of cohomology dimensions over `k` is the fibre Euler characteristic at the
point of `Spec k`. -/
theorem finsum_finrank_eq_fibreCoherent {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [IsProper q] (M : Y.Modules) [M.IsFinitePresentation]
    (y : Spec (.of k)) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k q M n) : ℤ)) =
      fibreCoherentEulerCharacteristic q M y := by
  have := (isQuasicoherent_isFiniteType_of_isFinitePresentation M inferInstance).1
  unfold fibreCoherentEulerCharacteristic
  rw [eulerCharacteristic_eq_finsum]
  exact finsum_congr fun n => by rw [finrank_cohomology_fibre q M y n]

/-- Tag 0B9T for an invertible module: the fibre Euler characteristic is locally constant and
commutes with base change. -/
theorem fibreχ_invertible {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] (M : X.Modules) [M.IsFinitePresentation]
    (hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M) :
    IsLocallyConstant (fibreCoherentEulerCharacteristic f M) ∧
      ∀ {S' : Scheme.{u}} (g : S' ⟶ S),
        @fibreCoherentEulerCharacteristic _ _ (pullback.snd f g) _
            ((Scheme.Modules.pullback (pullback.fst f g)).obj M)
            (Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback _ M) =
          fibreCoherentEulerCharacteristic f M ∘ g.base := by
  have hfp : FinitePresentation f := FinitePresentation.mk inferInstance inferInstance inferInstance
  have := SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M 1
  have : M.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree M
  exact isLocallyConstant_fibreCoherentEulerCharacteristic_and_baseChange _ hfp M
    (VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree _ M)

open Stacks.Picard in
/-- **The degree on a rational fibre** of the class of an invertible module `L` on `X`, for a proper
flat family `f : X ⟶ S`, is `χ(L_s) - χ(𝒪_s)` at the image point of the rational point `g`. -/
theorem ofSchemeDegree_pullback_eq {k : Type u} [Field k] {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : Spec (.of k) ⟶ S)
    (hd : topologicalKrullDim (pullback f g : Scheme.{u}) ≤ 1)
    (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf
      (Stacks.RingedSpace.structureIsSheaf X.toRingedSpace) L)
    [L.IsFinitePresentation] (y : Spec (.of k)) :
    ofSchemeDegree k (pullback.snd f g) hd
      (schemePullbackClass (pullback.fst f g)
        (Stacks.SheafOfModules.picardClass X.presheaf
          (Stacks.RingedSpace.structureIsSheaf X.toRingedSpace) L hL)) =
      fibreCoherentEulerCharacteristic f L (g.base y) -
        @fibreCoherentEulerCharacteristic _ _ f _
          (SheafOfModules.unit X.ringCatSheaf)
          (Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit _) (g.base y) := by
  have hLinv := isInvertible_ringCatSheaf_of_isInvertible L hL
  have h1 := congrFun ((fibreχ_invertible f L hLinv).2 g) y
  have : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit _
  have h2 := congrFun ((fibreχ_invertible f (SheafOfModules.unit X.ringCatSheaf)
    (Stacks.AlgebraicGeometry.Tag09NY.isInvertible_unit _)).2 g) y
  show ofSchemeDegree k (pullback.snd f g) hd
    (pullbackClass (pullback.fst f g).toLRSHom.toShHom _) = _
  rw [pullbackClass_classOf (pullback.fst f g).toLRSHom.toShHom L hL]
  refine (ofSchemeDegree_picardClass k _ hd _ _).trans ?_
  unfold invertibleCurveDegree
  have e := Scheme.Modules.pullbackUnitIso (pullback.fst f g)
  rw [show (Stacks.RingedSpace.pullbackFunctor (pullback.fst f g).toLRSHom.toShHom).obj L =
    (Scheme.Modules.pullback (pullback.fst f g)).obj L from rfl]
  have h3 := finsum_finrank_eq_fibreCoherent (pullback.snd f g)
    ((Scheme.Modules.pullback (pullback.fst f g)).obj L) y
  have := Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback
    (pullback.fst f g) (SheafOfModules.unit X.ringCatSheaf)
  have h4 := finsum_finrank_eq_fibreCoherent (pullback.snd f g)
    ((Scheme.Modules.pullback (pullback.fst f g)).obj (SheafOfModules.unit X.ringCatSheaf)) y
  have h5 : (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k (pullback.snd f g)
      (pullback f g : Scheme.{u}).unitModule n) : ℤ)) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k (pullback.snd f g)
      ((Scheme.Modules.pullback (pullback.fst f g)).obj X.unitModule) n) : ℤ) :=
    finsum_congr fun n => by rw [finrank_cohomologyOverField_eq_of_iso k _ e n]
  rw [h3]
  exact (congrArg (_ - ·) (h5.trans h4)).trans (congrArg₂ (· - ·) h1 h2)

open Stacks.SheafOfModules in
/-- The two pullback maps on Picard groups of schemes agree. -/
theorem pullbackPicardHom_eq_schemePullbackClass {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (x : Y.picardGroup) :
    pullbackPicardHom φ x = Stacks.Picard.schemePullbackClass φ x := by
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x
  refine (pullbackPicardHom_picardClass φ L hL).trans ?_
  exact (Stacks.Picard.pullbackClass_classOf φ.toLRSHom.toShHom L hL).symm

/-- `s ↦ χ(L_s) - χ(𝒪_s)` is locally constant. -/
theorem isLocallyConstant_fibreχ_sub {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] (L : X.Modules) [L.IsFinitePresentation]
    (hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L) :
    IsLocallyConstant (fun s : S => fibreCoherentEulerCharacteristic f L s -
        @fibreCoherentEulerCharacteristic _ _ f _ (SheafOfModules.unit X.ringCatSheaf)
          (Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit _) s) := by
  have : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit _
  exact (fibreχ_invertible f L hL).1.comp₂
    (fibreχ_invertible f (SheafOfModules.unit X.ringCatSheaf)
      (Stacks.AlgebraicGeometry.Tag09NY.isInvertible_unit _)).1 (· - ·)

end KLOS.Neron.Spec
end
