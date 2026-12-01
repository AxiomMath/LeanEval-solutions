module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Final

set_option maxSynthPendingDepth 3

/-!
# The point-free degree-zero Picard functor `Pic⁰_{C/K}`

For a smooth projective geometrically connected curve `C/K` without a rational point, with
`Pic_{C/K}` representable (PIC-1), we define the sub-functor `F⁰ = degZeroFunctor` of the Picard
functor without choosing a point: `ξ ∈ Pic_{C/K}(T)` has degree zero iff for every field-valued
point `x : Spec L → T` such that `C_L` has an `L`-point, the restriction of `ξ` to `Spec L` is the
image of a class of degree `0` on `C_L` (`Pic(C_L) → Pic_{C/K}(L)` is bijective for such `L`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]

/-- `ξ ∈ Pic_{C/K}(T)` has degree zero (point-free definition). -/
def IsDegZero (T : BigFppfOver B (Spec (CommRingCat.of K)) hk)
    (ξ : (picardFunctor B hX hk fb).obj (op T)) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))
    (x : fieldObj B hk L hL ⟶ T),
    (∃ τ : Spec (CommRingCat.of L) ⟶ baseChange B hX hk fb (fieldObj B hk L hL),
      τ ≫ fieldCurve B hX hk fb L hL = 𝟙 _) →
    ∃ y : picardAt B hX hk fb (fieldObj B hk L hL),
      y ∈ picDegZero (fieldCurve B hX hk fb L hL) ∧
        toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) y =
          (picardFunctor B hX hk fb).map x.op ξ

theorem IsDegZero.zero (T : BigFppfOver B (Spec (CommRingCat.of K)) hk) :
    IsDegZero B hX hk fb T 0 := by
  intro L _ _ hL x hτ
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero, picardFunctor_map_zero]

theorem IsDegZero.add {T : BigFppfOver B (Spec (CommRingCat.of K)) hk}
    {a b : (picardFunctor B hX hk fb).obj (op T)} (ha : IsDegZero B hX hk fb T a)
    (hb : IsDegZero B hX hk fb T b) : IsDegZero B hX hk fb T (a + b) := by
  intro L _ _ hL x hτ
  obtain ⟨y₁, h₁, e₁⟩ := ha L hL x hτ
  obtain ⟨y₂, h₂, e₂⟩ := hb L hL x hτ
  refine ⟨y₁ + y₂, add_mem h₁ h₂, ?_⟩
  rw [map_add, e₁, e₂, picardFunctor_map_add]

theorem IsDegZero.neg {T : BigFppfOver B (Spec (CommRingCat.of K)) hk}
    {a : (picardFunctor B hX hk fb).obj (op T)} (ha : IsDegZero B hX hk fb T a) :
    IsDegZero B hX hk fb T (-a) := by
  intro L _ _ hL x hτ
  obtain ⟨y₁, h₁, e₁⟩ := ha L hL x hτ
  refine ⟨-y₁, neg_mem h₁, ?_⟩
  rw [map_neg, e₁]
  exact (map_neg (AddMonoidHom.mk' ((picardFunctor B hX hk fb).map x.op) (fun u v =>
    picardFunctor_map_add B hX hk fb x u v)) a).symm

theorem IsDegZero.map {T U : BigFppfOver B (Spec (CommRingCat.of K)) hk} (g : T ⟶ U)
    {a : (picardFunctor B hX hk fb).obj (op U)} (ha : IsDegZero B hX hk fb U a) :
    IsDegZero B hX hk fb T ((picardFunctor B hX hk fb).map g.op a) := by
  intro L _ _ hL x hτ
  obtain ⟨y, h, e⟩ := ha L hL (x ≫ g) hτ
  refine ⟨y, h, ?_⟩
  rw [e, op_comp, Functor.map_comp]
  rfl

/-- **`Pic⁰_{C/K}(T)`**, as a subgroup of `Pic_{C/K}(T)` (point-free). -/
def degZeroSubgroup (T : BigFppfOver B (Spec (CommRingCat.of K)) hk) :
    AddSubgroup ((picardFunctor B hX hk fb).obj (op T)) where
  carrier := {ξ | IsDegZero B hX hk fb T ξ}
  zero_mem' := IsDegZero.zero B hX hk fb T
  add_mem' ha hb := IsDegZero.add B hX hk fb ha hb
  neg_mem' ha := IsDegZero.neg B hX hk fb ha

/-- The functor `F⁰ : T ↦ Pic⁰_{C/K}(T)` (valued in types). -/
def degZeroFunctor : (BigFppfOver B (Spec (CommRingCat.of K)) hk)ᵒᵖ ⥤ Type (u + 1) where
  obj T := degZeroSubgroup B hX hk fb T.unop
  map {T U} g := TypeCat.ofHom (fun a =>
    ⟨(picardFunctor B hX hk fb).map g a.1, IsDegZero.map B hX hk fb g.unop a.2⟩)
  map_id T := ConcreteCategory.hom_ext _ _ (fun a =>
    Subtype.ext (ConcreteCategory.congr_hom ((picardFunctor B hX hk fb).map_id T) a.1))
  map_comp g g' := ConcreteCategory.hom_ext _ _ (fun a =>
    Subtype.ext (Functor.map_comp_apply (picardFunctor B hX hk fb) g g' a.1))

end KLOS.Neron.Spec.Pless

end
