module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Regular

set_option maxSynthPendingDepth 3

/-!
# Stalks of a base change of a closed subscheme

* `exists_stalk_equiv_pullback_comp`: for a closed subscheme `Z = V(I) ⊆ Y`, a morphism `b : Y ⟶ S`
  and `y : T ⟶ S`, the stalk of `Z ×_S T` at a point `z` is the stalk of `Y ×_S T` at a point `x`
  (above `z`) modulo the image of the stalk of `I`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.GC

/-- **Stalk of the base change of a closed subscheme.**  Let `I` be an ideal sheaf on `Y`,
`b : Y ⟶ S`, `y : T ⟶ S`, and `z` a point of `(V(I) ×_S T)`, where `V(I) → S` is `ι ≫ b`.
There is a point `x` of `Y ×_S T`, mapping to `ι (fst z)` under `fst`, such that
`𝒪_{V(I)×T, z} ≅ 𝒪_{Y×T, x} / (I_{ι(fst z)} · 𝒪_{Y×T,x})`.  (Pasting of pullbacks plus
`Scheme.Hom.stalkMap` of the closed immersion `V(I)×_Y (Y×_S T) → Y×_S T`.) -/
theorem exists_stalk_equiv_pullback_comp {Y S T : Scheme.{u}} (I : Y.IdealSheafData) (b : Y ⟶ S)
    (y : T ⟶ S) (z : ↥(pullback (I.subschemeι ≫ b) y)) :
    ∃ x : ↥(pullback b y), pullback.fst b y x = I.subschemeι (pullback.fst (I.subschemeι ≫ b) y z) ∧
      Nonempty ((pullback (I.subschemeι ≫ b) y).presheaf.stalk z ≃+*
        ((pullback b y).presheaf.stalk x ⧸
          Ideal.map ((pullback.fst b y).stalkMap x).hom
            (IdealSheafData.stalk I (pullback.fst b y x)))) := by
  set p := pullback.fst b y with hp
  let ψ : pullback (I.subschemeι ≫ b) y ≅ (I.comap p).subscheme :=
    (pullbackRightPullbackFstIso b y I.subschemeι).symm ≪≫ pullbackSymmetry _ _ ≪≫
      (I.comapIso p).symm
  have hψ : ψ.hom ≫ (I.comap p).subschemeι ≫ p =
      pullback.fst (I.subschemeι ≫ b) y ≫ I.subschemeι := by
    have h1 : ψ.hom ≫ (I.comap p).subschemeι = (pullbackRightPullbackFstIso b y I.subschemeι).inv
        ≫ pullback.snd I.subschemeι p := by
      simp [ψ]
      exact pullbackSymmetry_hom_comp_fst _ _
    rw [← Category.assoc, h1, Category.assoc, ← pullback.condition,
      pullbackRightPullbackFstIso_inv_fst_assoc]
  refine ⟨((I.comap p).subschemeι) (ψ.hom z), ?_, ?_⟩
  · have := congrArg (fun f => f z) (congrArg (fun f => f.base) hψ)
    simpa using this
  · set w := ψ.hom z with hw
    have hsurj : Function.Surjective ((I.comap p).subschemeι.stalkMap w).hom :=
      (I.comap p).subschemeι.stalkMap_surjective w
    have hker : RingHom.ker ((I.comap p).subschemeι.stalkMap w).hom =
        Ideal.map (p.stalkMap ((I.comap p).subschemeι w)).hom
          (IdealSheafData.stalk I (p ((I.comap p).subschemeι w))) := by
      rw [IdealSheafData.ker_subschemeι_stalkMap_eq, IdealSheafData.stalk_comap]
    have e1 : (pullback (I.subschemeι ≫ b) y).presheaf.stalk z ≃+*
        (I.comap p).subscheme.presheaf.stalk w :=
      (asIso (ψ.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm
    refine ⟨e1.trans ((RingHom.quotientKerEquivOfSurjective hsurj).symm.trans
      (Ideal.quotEquivOfEq ?_))⟩
    rw [hker]

end KLOS.Ji.GC
