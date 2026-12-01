module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.AbelianVariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Jacobian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.LineBundles

set_option maxSynthPendingDepth 3

/-!
# `exists_height`: assembly

`J-model` gives an abelian variety `A/L` with `A(L) ≃+ Pic⁰(C)`; `W1` a Weil height on `L`;
`AV-ht` a quasi-quadratic Northcott function on `A(L)`; `H-alg` shifts it to the required height.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.MordellWeil.Height

/-- **Height with Northcott on `Pic⁰` of a pointed curve over a number field.** -/
theorem exists_height_pointed (L : Type u) [Field L] [NumberField L] (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f]
    [IsProper f] [Smooth f] [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ h : picardDegreeZero L f hdim → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ B : ℝ, {x | h x ≤ B}.Finite) ∧
      (∀ y, ∃ c : ℝ, ∀ x, h (x + y) ≤ 2 * h x + c) ∧
      (∃ c : ℝ, ∀ x, 4 * h x ≤ h (2 • x) + c) := by
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_abelianVariety_model L C f hdim σ hσ
  obtain ⟨h, c, hN, hpar, hdup⟩ :=
    exists_quasi_height L (hasProjHeight_of_numberField L) A
  refine exists_height_of_parallelogram (fun x => h (e.symm x)) (fun B => ?_) c
    (fun x y => ?_) (fun x => ?_)
  · refine ((hN B).image e).subset fun x hx => ⟨e.symm x, hx, by simp⟩
  · simpa using hpar (e.symm x) (e.symm y)
  · simpa using hdup (e.symm x)

end KLOS.MordellWeil.Height

end
