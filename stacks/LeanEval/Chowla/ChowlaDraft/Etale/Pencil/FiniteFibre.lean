module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.EtaleLocalLA
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.FiniteBaseChangeStrictHenselization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictlyHenselianStrictHenselization
public import StacksFrontier.AlgebraicGeometry.Size.FlatSurjective

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A finite fibre over a strict henselization is a disjoint union of strict henselizations

Let `f : X' ⟶ Y'` be a morphism, `x` a geometric point of `X'` and `y = f x`.  The square of étale
local rings of `X' ×_{Y'} Spec 𝒪^{sh}_{Y',y}` at the geometric point determined by `x` is a pushout
(Stacks 0GIP), whence `sH(X' ×_{Y'} Spec 𝒪^{sh}_{Y',y}, x₁) ≅ sH(X', x)`.  An open and closed
strictly henselian local piece `Z` of the base change through which `x₁` factors is its own strict
henselization and is étale over the base change, so `Z ≅ sH(X', x)` compatibly with the maps to the
base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.SmoothBaseChange

universe u

namespace ChowlaDraft.Pencil

variable (B : BigEtaleSite.{u}) {X' Y' : Scheme.{u}}

/-- The geometric point of `X'` underlying `x₁` is `x`. -/
theorem baseChangePoint_map_fst (hY : B.Contains Y') (f : X' ⟶ Y') (x : GeometricPoint X') :
    (strictHenselizationBaseChangePoint B hY f x).map
      (pullback.fst f (strictHenselizationToBase B Y' hY (x.map f))) = x :=
  congrArg (fun h => (⟨x.residueField, h⟩ : GeometricPoint X')) (pullback.lift_fst _ _ _)

/-- The map `sH(P, x₁) ⟶ sH(X', x)` induced by the first projection of `P = X' ×_{Y'} sH(Y', y)`. -/
def baseChangeFstSquareMap (hX : B.Contains X') (hY : B.Contains Y') (f : X' ⟶ Y')
    (x : GeometricPoint X') :
    strictHenselization B _ (contains_strictHenselizationBaseChange B hX hY f x)
        (strictHenselizationBaseChangePoint B hY f x) ⟶ strictHenselization B X' hX x :=
  strictHenselizationSquareMap B (contains_strictHenselizationBaseChange B hX hY f x) hX
      (pullback.fst f (strictHenselizationToBase B Y' hY (x.map f)))
      (strictHenselizationBaseChangePoint B hY f x) ≫
    eqToHom (congrArg (strictHenselization B X' hX) (baseChangePoint_map_fst B hY f x))

theorem isIso_baseChangeFstSquareMap (hX : B.Contains X') (hY : B.Contains Y') (f : X' ⟶ Y')
    (x : GeometricPoint X') : IsIso (baseChangeFstSquareMap B hX hY f x) := by
  have hpo := isPushout_strictHenselizationBaseChange B hX hY f x
  have ha0 := isIso_baseChangeStrictHenselizationMap B hY f x
  have ha : IsIso (CommRingCat.ofHom (baseChangeEtaleLocalRingHom B hY
      (contains_strictHenselization B Y' hY (x.map f))
      (IsPullback.of_hasPullback f (strictHenselizationToBase B Y' hY (x.map f)))
      (strictHenselizationBaseChangePoint B hY f x))) := by
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom (baseChangeEtaleLocalRingHom B hY
      (contains_strictHenselization B Y' hY (x.map f))
      (IsPullback.of_hasPullback f (strictHenselizationToBase B Y' hY (x.map f)))
      (strictHenselizationBaseChangePoint B hY f x))).op) := ha0
    have := isIso_of_fully_faithful Scheme.Spec (CommRingCat.ofHom (baseChangeEtaleLocalRingHom B hY
      (contains_strictHenselization B Y' hY (x.map f))
      (IsPullback.of_hasPullback f (strictHenselizationToBase B Y' hY (x.map f)))
      (strictHenselizationBaseChangePoint B hY f x))).op
    exact (isIso_op_iff _).1 this
  have hd := hpo.isIso_inr_of_isIso
  have : IsIso (strictHenselizationSquareMap B (contains_strictHenselizationBaseChange B hX hY f x) hX
      (pullback.fst f (strictHenselizationToBase B Y' hY (x.map f)))
      (strictHenselizationBaseChangePoint B hY f x)) := by
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom (etaleLocalRingHom B (contains_strictHenselizationBaseChange B hX hY f x) hX (pullback.fst _ _) (strictHenselizationBaseChangePoint B hY f x))).op) := inferInstance
    exact this
  unfold baseChangeFstSquareMap
  infer_instance

/-- The piece of the finite fibre `X' ×_{Y'} 𝒪^{sh}_{Y',y}`: the canonical map from the strict
henselization of `X'` at a geometric point `x` lying over `y`. -/
noncomputable def finiteFibreStrictHenselizationPiece {X' Y' : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X') (hY : B.Contains Y') (f : X' ⟶ Y') (y : GeometricPoint Y')
    (x : GeometricPoint X') (hxy : x.map f = y) :
    strictHenselization B X' hX x ⟶ pullback f (strictHenselizationToBase B Y' hY y) := by
  subst hxy
  exact pullback.lift (strictHenselizationToBase B X' hX x)
    (strictHenselizationSquareMap B hX hY f x)
    (strictHenselizationSquareMap_comp B hX hY f x).symm


variable (hX : B.Contains X') (hY : B.Contains Y') (f : X' ⟶ Y') (x : GeometricPoint X')

theorem baseChangeFstSquareMap_comp :
    baseChangeFstSquareMap B hX hY f x ≫ strictHenselizationToBase B X' hX x =
      strictHenselizationToBase B _ (contains_strictHenselizationBaseChange B hX hY f x)
        (strictHenselizationBaseChangePoint B hY f x) ≫
        pullback.fst f (strictHenselizationToBase B Y' hY (x.map f)) := by
  unfold baseChangeFstSquareMap
  rw [Category.assoc, eqToHom_strictHenselizationToBase (baseChangePoint_map_fst B hY f x),
    strictHenselizationSquareMap_comp]

theorem geometricPoint_comp_baseChangeFstSquareMap :
    geometricPointToStrictHenselization B _ (contains_strictHenselizationBaseChange B hX hY f x)
        (strictHenselizationBaseChangePoint B hY f x) ≫ baseChangeFstSquareMap B hX hY f x =
      geometricPointToStrictHenselization B X' hX x := by
  unfold baseChangeFstSquareMap
  rw [← Category.assoc, geometricPointToStrictHenselization_strictHenselizationSquareMap,
    geometricPointToStrictHenselization_eqToHom (baseChangePoint_map_fst B hY f x)]
  exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)

/-- The piece of the finite fibre at `x` is the inverse of `sH(P, x₁) ≅ sH(X', x)` followed by the
structure map `sH(P, x₁) ⟶ P`. -/
theorem finiteFibrePiece_eq_inv [IsIso (baseChangeFstSquareMap B hX hY f x)] :
    finiteFibreStrictHenselizationPiece B hX hY f (x.map f) x rfl =
      inv (baseChangeFstSquareMap B hX hY f x) ≫
        strictHenselizationToBase B _ (contains_strictHenselizationBaseChange B hX hY f x)
          (strictHenselizationBaseChangePoint B hY f x) := by
  have hpiece : finiteFibreStrictHenselizationPiece B hX hY f (x.map f) x rfl =
      pullback.lift (strictHenselizationToBase B X' hX x) (strictHenselizationSquareMap B hX hY f x)
        (strictHenselizationSquareMap_comp B hX hY f x).symm := rfl
  have hcomp := baseChangeFstSquareMap_comp B hX hY f x
  have hpt := geometricPoint_comp_baseChangeFstSquareMap B hX hY f x
  rw [hpiece]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, ← hcomp, IsIso.inv_hom_id_assoc]
  · rw [pullback.lift_snd]
    refine (existsUnique_strictHenselizationSquareMap B hX hY f x).unique
      ⟨strictHenselizationSquareMap_comp B hX hY f x,
        geometricPointToStrictHenselization_strictHenselizationSquareMap B hX hY f x⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc, ← pullback.condition,
        ← Category.assoc (strictHenselizationToBase B _ _ _), ← hcomp, Category.assoc,
        IsIso.inv_hom_id_assoc]
    · have h1 : geometricPointToStrictHenselization B X' hX x ≫
          inv (baseChangeFstSquareMap B hX hY f x) =
          geometricPointToStrictHenselization B _
            (contains_strictHenselizationBaseChange B hX hY f x)
            (strictHenselizationBaseChangePoint B hY f x) :=
        (IsIso.comp_inv_eq _).2 hpt.symm
      have h3 : geometricPointToStrictHenselization B X' hX x ≫
          inv (baseChangeFstSquareMap B hX hY f x) ≫
          strictHenselizationToBase B _ (contains_strictHenselizationBaseChange B hX hY f x)
            (strictHenselizationBaseChangePoint B hY f x) =
          (strictHenselizationBaseChangePoint B hY f x).hom :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ strictHenselizationToBase B _
            (contains_strictHenselizationBaseChange B hX hY f x)
            (strictHenselizationBaseChangePoint B hY f x)) h1).trans
          (geometricPointToStrictHenselization_comp B _
            (contains_strictHenselizationBaseChange B hX hY f x)
            (strictHenselizationBaseChangePoint B hY f x)))
      exact (congrArg (· ≫ pullback.snd _ _) h3).trans (pullback.lift_snd _ _ _)

/-- **A strictly henselian open piece of the base change through which `x₁` factors is the strict
henselization of `X'` at `x`**: there is an isomorphism `sH(X', x) ≅ Z` over the base change. -/
theorem exists_isIso_comp_eq_piece {R : Type u} [CommRing R] [StrictlyHenselianLocalRing R]
    (ι : Spec (.of R) ⟶ pullback f (strictHenselizationToBase B Y' hY (x.map f)))
    [IsOpenImmersion ι] (p : x.source ⟶ Spec (.of R))
    (hp : p ≫ ι = (strictHenselizationBaseChangePoint B hY f x).hom)
    (hcl : p (default : x.source) = IsLocalRing.closedPoint R) :
    ∃ N : strictHenselization B X' hX x ⟶ Spec (.of R), IsIso N ∧
      N ≫ ι = finiteFibreStrictHenselizationPiece B hX hY f (x.map f) x rfl := by
  have hP := contains_strictHenselizationBaseChange B hX hY f x
  have hZ : B.Contains (Spec (.of R)) :=
    lt_of_le_of_lt (Scheme.size_le_of_isOpenImmersion ι) hP
  let z : GeometricPoint (Spec (.of R)) := ⟨x.residueField, p⟩
  have hz : z.map ι = strictHenselizationBaseChangePoint B hY f x :=
    congrArg (fun h => (⟨x.residueField, h⟩ : GeometricPoint _)) hp
  haveI := isIso_baseChangeFstSquareMap B hX hY f x
  haveI hθ : IsIso (strictHenselizationToBase B (Spec (.of R)) hZ z) :=
    isIso_strictHenselizationToBase_of_strictlyHenselian B R hZ z hcl
  haveI : IsIso (strictHenselizationSquareMap B hZ hP ι z) :=
    isIso_strictHenselizationSquareMap_of_etale B hZ hP ι z
  let sq := strictHenselizationSquareMap B hZ hP ι z ≫
    eqToHom (congrArg (strictHenselization B _ hP) hz)
  have hsq : sq ≫ strictHenselizationToBase B _ hP (strictHenselizationBaseChangePoint B hY f x) =
      strictHenselizationToBase B (Spec (.of R)) hZ z ≫ ι := by
    rw [Category.assoc, eqToHom_strictHenselizationToBase hz, strictHenselizationSquareMap_comp]
  refine ⟨inv (baseChangeFstSquareMap B hX hY f x) ≫ inv sq ≫
    strictHenselizationToBase B (Spec (.of R)) hZ z, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, ← hsq, IsIso.inv_hom_id_assoc,
    finiteFibrePiece_eq_inv B hX hY f x]

/-- **One piece of the finite fibre**, in terms of the data `(K, xh, yh)` of the geometric points and
a strictly henselian open piece `Spec R ⟶ X' ×_{Y'} sH(Y', y)` of the base change, integral over
`sH(Y', y)`, whose geometric point `p` lies over `xh` and over the canonical point of `sH(Y', y)`. -/
theorem exists_isIso_comp_eq_piece_of_lifts (hX : B.Contains X') (hY : B.Contains Y')
    (f : X' ⟶ Y') (K : Type u) [Field K] [IsAlgClosed K]
    (xh : Spec (.of K) ⟶ X') (yh : Spec (.of K) ⟶ Y') (hh : xh ≫ f = yh)
    (hxy : (⟨K, xh⟩ : GeometricPoint X').map f = ⟨K, yh⟩)
    {R : Type u} [CommRing R] [StrictlyHenselianLocalRing R]
    (ι : Spec (.of R) ⟶ pullback f (strictHenselizationToBase B Y' hY (⟨K, yh⟩ : GeometricPoint Y')))
    [IsOpenImmersion ι]
    [IsIntegralHom (ι ≫ pullback.snd f (strictHenselizationToBase B Y' hY
      (⟨K, yh⟩ : GeometricPoint Y')))]
    (p : Spec (.of K) ⟶ Spec (.of R))
    (hfst : p ≫ ι ≫ pullback.fst _ _ = xh)
    (hsnd : p ≫ ι ≫ pullback.snd _ _ =
      geometricPointToStrictHenselization B Y' hY (⟨K, yh⟩ : GeometricPoint Y')) :
    ∃ N : strictHenselization B X' hX (⟨K, xh⟩ : GeometricPoint X') ⟶ Spec (.of R), IsIso N ∧
      N ≫ ι = finiteFibreStrictHenselizationPiece B hX hY f ⟨K, yh⟩ ⟨K, xh⟩ hxy := by
  subst hh
  have hcl : p (default : (⟨K, xh⟩ : GeometricPoint X').source) = IsLocalRing.closedPoint R := by
    refine base_eq_closedPoint_of_isIntegralHom (ι ≫ pullback.snd _ _) p default ?_
    rw [hsnd]
    exact geometricPointToStrictHenselization_base_default B Y' hY _
  have hp : p ≫ ι = (strictHenselizationBaseChangePoint B hY f
      (⟨K, xh⟩ : GeometricPoint X')).hom := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (hfst.trans (pullback.lift_fst _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (hsnd.trans (pullback.lift_snd _ _ _).symm)
  exact exists_isIso_comp_eq_piece B hX hY f ⟨K, xh⟩ ι p hp hcl

end ChowlaDraft.Pencil

end
