module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.BaseChange

set_option maxSynthPendingDepth 3

/-!
# Base change of morphisms of `k`-schemes (`bcMapEq`)

Split off from `KernelExt.lean` so that it can be imported without the Néron torsion descent chain
(`KernelExt` imports `NTDm`, which imports `NodesLnt`, which imports `LangNeronCurve`; the glue
machinery of the Lang–Néron core needs `bcMapEq` only).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

namespace Ext

section BC

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

open KLOS.Lefschetz in
/-- The structure morphism `Spec K ⟶ Spec k`. -/
abbrev specK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

/-- Base change of a morphism `a : A ⟶ B` of `k`-schemes, with the structure morphism of the source
given as `h'` with `a ≫ g = h'` (so that the source can be, e.g., `T` over `Spec k` through
`π ≫ j ≫ toSpec`). -/
def bcMapEq {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)} {h' : A ⟶ Spec (.of k)}
    (hh : a ≫ g = h') : Bertini.baseChange h' K ⟶ Bertini.baseChange g K :=
  pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
    (by rw [Category.assoc, hh, pullback.condition])

theorem bcMapEq_fst {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)}
    {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    bcMapEq K a hh ≫ Lefschetz.bcProj g K = Lefschetz.bcProj h' K ≫ a := by
  unfold bcMapEq; exact pullback.lift_fst _ _ _

theorem bcMapEq_snd {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)}
    {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    bcMapEq K a hh ≫ Lefschetz.bcStruct g K = Lefschetz.bcStruct h' K := by
  unfold bcMapEq; exact pullback.lift_snd _ _ _

theorem bcMapEq_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) {g : C ⟶ Spec (.of k)}
    {h' : B ⟶ Spec (.of k)} {h'' : A ⟶ Spec (.of k)} (hh : b ≫ g = h') (hh' : a ≫ h' = h'') :
    bcMapEq K a hh' ≫ bcMapEq K b hh = bcMapEq K (a ≫ b) (by rw [Category.assoc, hh, hh']) := by
  refine pullback.hom_ext ?_ ?_
  · show (bcMapEq K a hh' ≫ bcMapEq K b hh) ≫ Lefschetz.bcProj g K =
      bcMapEq K (a ≫ b) _ ≫ Lefschetz.bcProj g K
    rw [Category.assoc, bcMapEq_fst, ← Category.assoc, bcMapEq_fst, Category.assoc,
      bcMapEq_fst]
  · show (bcMapEq K a hh' ≫ bcMapEq K b hh) ≫ Lefschetz.bcStruct g K =
      bcMapEq K (a ≫ b) _ ≫ Lefschetz.bcStruct g K
    rw [Category.assoc, bcMapEq_snd, bcMapEq_snd, bcMapEq_snd]

/-- The square defining `bcMapEq` is cartesian. -/
theorem isPullback_bcMapEq {A B : Scheme.{u}} (a : A ⟶ B) {g : B ⟶ Spec (.of k)}
    {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    IsPullback (bcMapEq K a hh) (Lefschetz.bcProj h' K) (Lefschetz.bcProj g K) a := by
  subst hh
  refine IsPullback.of_right ?_ (bcMapEq_fst K a rfl) (IsPullback.of_hasPullback g (specK K)).flip
  rw [bcMapEq_snd]
  exact (IsPullback.of_hasPullback (a ≫ g) (specK K)).flip

instance isOpenImmersion_bcMapEq {A B : Scheme.{u}} (a : A ⟶ B) [IsOpenImmersion a]
    {g : B ⟶ Spec (.of k)} {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    IsOpenImmersion (bcMapEq K a hh) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_bcMapEq K a hh).flip ‹_›

instance isClosedImmersion_bcMapEq {A B : Scheme.{u}} (a : A ⟶ B) [IsClosedImmersion a]
    {g : B ⟶ Spec (.of k)} {h' : A ⟶ Spec (.of k)} (hh : a ≫ g = h') :
    IsClosedImmersion (bcMapEq K a hh) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_bcMapEq K a hh).flip ‹_›

end BC

end Ext

end KLOS.Ji

end
