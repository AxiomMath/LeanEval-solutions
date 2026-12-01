module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH5StalkRel

set_option maxSynthPendingDepth 3

/-!
# `PicH5StalkUnit`: polynomials in the coordinate `t` become units in the stalk at a point over the
generic point of the line
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

universe u

namespace KLOS.Lsim

theorem polyAtCoord_ne_zero_stalk {K : Type u} [Field K] {P : K[X]} (hP : P ≠ 0) :
    polyAtCoord P ≠ 0 := by
  rw [← lineIso_hom_appTop_polyAtCoord]
  intro h
  have hinj : ∀ x : Γ(Stacks.Chow.specPolynomial K, ⊤), (lineIso K).hom.appTop x = 0 → x = 0 := by
    intro x hx
    have := congrArg (fun y => (lineIso K).inv.appTop y) hx
    simp only [map_zero] at this
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop] at this
    simpa using this
  have h2 := hinj _ h
  have h3 : (Scheme.ΓSpecIso (.of K[X])).hom ((Scheme.ΓSpecIso (.of K[X])).inv P) = 0 := by
    rw [h2]; exact map_zero _
  exact hP (by simpa using h3)

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens}

theorem isUnit_stalk_polyAtCoord (w : graphOver L s₀ s₁ gS Uo)
    (hw : graphOverToLine L s₀ s₁ gS Uo w = genericPoint (Line K)) {P : K[X]} (hP : P ≠ 0) :
    IsUnit (((graphOver L s₀ s₁ gS Uo).presheaf.germ ⊤ w trivial).hom
      ((graphOverToLine L s₀ s₁ gS Uo).appTop (polyAtCoord P))) := by
  have h := stalkMapOfEq_germ (graphOverToLine L s₀ s₁ gS Uo) w _ hw (polyAtCoord P)
  rw [← h]
  refine (IsUnit.map _ ?_)
  have hne := polyAtCoord_ne_zero_stalk hP
  have hinj := Scheme.germToFunctionField_injective (Line K) ⊤
  have h0 : (Scheme.germToFunctionField (Line K) ⊤).hom (polyAtCoord P) ≠ 0 := by
    intro h0
    exact hne (hinj (h0.trans (map_zero _).symm))
  exact (isUnit_iff_ne_zero (G₀ := (Line K).functionField)).2 h0

end KLOS.Lsim

end
