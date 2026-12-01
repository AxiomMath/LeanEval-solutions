module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FinitePushforwardStalk.ComparisonMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bijectivity of the fibre components

For `f : X ⟶ Y` finite and `Ω` algebraically closed, the stalk of `f_* F` at a geometric point
`x : Spec Ω ⟶ Y` is the product over the lifts `y` of `x` of the stalks of `F` at `y`
(Stacks 03QP); the comparison map is the family `fibreComp f y hy F`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The fibre component `fibreComp` is the pushforward fibre map along the étale base change. -/
theorem fibreComp_eq_pushforwardFiberMap {x : Spec (.of Ω) ⟶ Y}
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) (y : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x) :
    fibreComp f y hy F = ChowlaDraft.PointAux.pushforwardFiberMap (smallEtaleBaseChange f)
      (etaleBaseChangeFiberMap f y x hy) F := by
  refine (Scheme.pointSmallEtale x).presheafFiber_hom_ext fun W v => ?_
  exact (germ_comp_fibreComp f hy F W v ((etaleBaseChangeFiberMap f y x hy).app W v)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
    (ChowlaDraft.PointAux.toPresheafFiber_pushforwardFiberMap (smallEtaleBaseChange f)
      (etaleBaseChangeFiberMap f y x hy) F W v).symm

/-- A finite morphism has finitely many geometric lifts. -/
instance finite_lifts [IsFinite f] (x : Spec (.of Ω) ⟶ Y) :
    Finite {y : Spec (.of Ω) ⟶ X // y ≫ f = x} :=
  finite_lifts_of_isFinite f x

/-- **Stalk of a finite pushforward** (Stacks 03QP): the family of fibre components is
bijective. -/
theorem bijective_fibreComp [IsAlgClosed Ω] [IsFinite f] {x : Spec (.of Ω) ⟶ Y}
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    Function.Bijective (fun (a : (smallEtaleStalkAb x).obj ((smallEtalePushforwardAb f).obj F))
      (t : {y : Spec (.of Ω) ⟶ X // y ≫ f = x}) => (fibreComp f t.1 t.2 F).hom a) := by
  have h := bijective_etalePushforwardFiberMaps f x F
  simp only [← fibreComp_eq_pushforwardFiberMap] at h
  exact h

/-- The additive isomorphism between the stalk of `f_* F` at `x` and the product of the stalks of
`F` at the lifts of `x`, given by the fibre components. -/
def fibreCompAddEquiv [IsAlgClosed Ω] [IsFinite f] {x : Spec (.of Ω) ⟶ Y}
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    (smallEtaleStalkAb x).obj ((smallEtalePushforwardAb f).obj F) ≃+
      ((t : {y : Spec (.of Ω) ⟶ X // y ≫ f = x}) → (smallEtaleStalkAb t.1).obj F) :=
  AddEquiv.ofBijective
    (show _ →+ ((t : {y : Spec (.of Ω) ⟶ X // y ≫ f = x}) → (smallEtaleStalkAb t.1).obj F) from
    { toFun := fun a t => (fibreComp f t.1 t.2 F).hom a
      map_zero' := by funext t; exact map_zero _
      map_add' := fun a b => by funext t; exact map_add _ _ _ })
    (bijective_fibreComp f F)

end ChowlaDraft.Pencil
