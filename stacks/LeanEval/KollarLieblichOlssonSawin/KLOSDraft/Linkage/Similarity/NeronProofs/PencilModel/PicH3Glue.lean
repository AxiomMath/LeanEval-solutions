module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicMrow
public import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

set_option maxSynthPendingDepth 3

/-!
# `PicH3Glue`: transporting a rational function across `W₀ ≅ V₀` and the class relation
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

theorem dffm_id_aux (X : Scheme.{u}) [IsIntegral X] :
    dominantFunctionFieldMap (𝟙 X) = RingHom.id _ := by
  ext x
  unfold dominantFunctionFieldMap
  simp

theorem dffm_congr_aux {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] {f g : A ⟶ B}
    [IsDominant f] [IsDominant g] (h : f = g) (x : B.functionField) :
    dominantFunctionFieldMap f x = dominantFunctionFieldMap g x := by
  subst h
  rfl

theorem dffm_iso_surj {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B] (e : A ≅ B) :
    Function.Surjective (dominantFunctionFieldMap e.hom) := by
  intro x
  refine ⟨dominantFunctionFieldMap e.inv x, ?_⟩
  rw [← RingHom.comp_apply, ← Stacks.Chow.dominantFunctionFieldMap_comp]
  simp [dffm_id_aux]

section

variable {W Y W0 Y0 : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNoetherian W]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNoetherian Y]
  [IsIntegral W0] [IsLocallyNoetherian W0] [IsNoetherian W0]
  [IsIntegral Y0] [IsLocallyNoetherian Y0] [IsNoetherian Y0]


/-- **Transport of a rational function.**  Let `π : W ⟶ Y` be dominant, `j : W0 ⟶ W`, `k : Y0 ⟶ Y`
dominant open immersions, `e : W0 ≅ Y0` with `j ≫ π = e.hom ≫ k`.  A rational function `f` on `W`
whose divisor vanishes on the prime divisors meeting `W0` is the pullback of a rational function
`f1` on `Y` whose divisor vanishes on the prime divisors meeting `Y0`. -/
theorem exists_pullback_function (π : W ⟶ Y) [IsDominant π] (j : W0 ⟶ W) (k : Y0 ⟶ Y)
    [IsOpenImmersion j] [IsDominant j] [IsOpenImmersion k] [IsDominant k] (e : W0 ≅ Y0)
    (he : j ≫ π = e.hom ≫ k) (f : (Stacks.Chow.rationalFunctions W)ˣ)
    (hf : ∀ Z : PrimeDivisor W, Z.genericPoint ∈ Set.range j → (principalDivisor W f).1 Z = 0) :
    ∃ f1 : (Stacks.Chow.rationalFunctions Y)ˣ,
      dominantFunctionFieldMap π ((Stacks.Chow.rationalFunctionsEquivFunctionField Y).val f1) =
        (Stacks.Chow.rationalFunctionsEquivFunctionField W).val f ∧
      ∀ b : PrimeDivisor Y, b.genericPoint ∈ Set.range k → (principalDivisor Y f1).1 b = 0 := by
  classical
  set F := (Stacks.Chow.rationalFunctionsEquivFunctionField W).val f with hFdef
  have hFne : F ≠ 0 :=
    (f.isUnit.map (Stacks.Chow.rationalFunctionsEquivFunctionField W).val.toRingHom).ne_zero
  obtain ⟨G, hG⟩ := dffm_iso_surj e (Stacks.Chow.functionFieldEquiv_openImmersion j F)
  set F1 := (Stacks.Chow.functionFieldEquiv_openImmersion k).symm G with hF1def
  have hkF1 : dominantFunctionFieldMap k F1 = G :=
    (Stacks.Chow.functionFieldEquiv_openImmersion k).apply_symm_apply G
  have hF1 : dominantFunctionFieldMap π F1 = F := by
    apply (Stacks.Chow.functionFieldEquiv_openImmersion j).injective
    have h1 : dominantFunctionFieldMap (j ≫ π) F1 = dominantFunctionFieldMap (e.hom ≫ k) F1 := by
      exact dffm_congr_aux he F1
    rw [Stacks.Chow.dominantFunctionFieldMap_comp, Stacks.Chow.dominantFunctionFieldMap_comp,
      RingHom.comp_apply, RingHom.comp_apply, hkF1] at h1
    exact h1.trans hG
  have hF1ne : F1 ≠ 0 := by
    intro h
    apply hFne
    rw [← hF1, h, map_zero]
  have hunit : IsUnit ((Stacks.Chow.rationalFunctionsEquivFunctionField Y).val.symm F1) :=
    (IsUnit.mk0 F1 hF1ne).map (Stacks.Chow.rationalFunctionsEquivFunctionField Y).val.symm
  refine ⟨hunit.unit, ?_, ?_⟩
  · have : (Stacks.Chow.rationalFunctionsEquivFunctionField Y).val (hunit.unit) = F1 := by
      rw [IsUnit.unit_spec]
      exact (Stacks.Chow.rationalFunctionsEquivFunctionField Y).val.apply_symm_apply F1
    rw [this, hF1]
  · rintro b ⟨y0, hy0⟩
    have hF1' : (Stacks.Chow.rationalFunctionsEquivFunctionField Y).val hunit.unit = F1 := by
      rw [IsUnit.unit_spec]
      exact (Stacks.Chow.rationalFunctionsEquivFunctionField Y).val.apply_symm_apply F1
    rw [principalDivisor_apply, hF1', ← hy0]
    have h2 : Y.ord F1 (k.base y0) = Y0.ord G y0 := by
      rw [← Stacks.Chow.ord_functionFieldEquiv_openImmersion k F1 y0]
      exact congrArg (fun x => Y0.ord x y0) hkF1
    rw [h2]
    set z : W0 := e.inv.base y0 with hz
    have hez : e.hom.base z = y0 := by
      rw [hz, ← Scheme.Hom.comp_apply]; simp
    have h3 : Y0.ord G y0 = W.ord F (j.base z) := by
      rw [← hez, ← Stacks.Chow.ord_functionFieldEquiv_openImmersion e.hom G z]
      change Scheme.ord (dominantFunctionFieldMap e.hom G) z = _
      rw [hG, Stacks.Chow.ord_functionFieldEquiv_openImmersion j F z]
    rw [h3]
    have hco : Order.coheight (j.base z) = 1 := by
      rw [coheight_eq_of_isOpenImmersion j, ← coheight_eq_of_isOpenImmersion e.hom, hez,
        ← coheight_eq_of_isOpenImmersion k, hy0]
      exact PrimeDivisor.coheight_genericPoint b
    have := hf (PrimeDivisor.ofCoheightOne (j.base z) hco)
      (by rw [PrimeDivisor.genericPoint_ofCoheightOne]; exact ⟨z, rfl⟩)
    rw [principalDivisor_apply, PrimeDivisor.genericPoint_ofCoheightOne] at this
    exact this

end

end KLOS.Lsim

end
