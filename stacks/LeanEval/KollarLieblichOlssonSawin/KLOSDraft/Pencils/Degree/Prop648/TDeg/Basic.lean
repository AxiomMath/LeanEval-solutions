module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.LocPrincipal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

set_option maxSynthPendingDepth 3

/-!
# The parameter curve of a pencil and the induced maps on curves (book 6.1.7, 6.2.6)

`F : PencilField f` with `trdeg_k F = 1`.  `PencilCurve f F` packages the smooth projective model
`Γ` of `F/k` (a normal proper integral curve over `k`) together with
* the place `pl y ∈ Γ` below a vertical prime divisor `y`,
* for every curve `C = closure {c}` of `X` missing the base locus `B`, the morphism
  `g_c : C → Γ` (the restriction of the rational map `X ⇢ Γ`, which is defined on `X \ B`),
  satisfying: fibre compatibility (`g_c(z) = pl y ↔ z ∈ closure(y-fibre)`) and the compatibility of
  `𝒪(mΔ_y)|_C` with `g_c^* 𝒪_Γ(m [pl y])` (since `Δ_y = div_0 (uniformizer)` is the
  pullback of the closed point `pl y`).

This is the only geometric input of `TDeg/Facts.lean`; its existence is `exists_pencilCurve`
(`TDeg/Leaves.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

/-- The fibre divisor `Δ` of the place below the vertical prime divisor `y`. -/
abbrev fDiv (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) : Div X :=
  @fibreDiv X _ _ k _ (functionFieldAlgebra f) F y

/-- The reduced integral curve `closure {c}`. -/
abbrev curveSch (c : X) : Scheme.{u} := (Stacks.Chow.integralComponentAt c).subscheme

/-- The closed immersion `closure {c} ⟶ X`. -/
abbrev curveι (c : X) : curveSch c ⟶ X := (Stacks.Chow.integralComponentAt c).subschemeι

theorem curveSch_isIntegral (c : X) : IsIntegral (curveSch c) :=
  Stacks.Chow.isIntegral_integralComponentAt c

attribute [local instance] curveSch_isIntegral

/-- The parameter curve `Γ` of a pencil field `F`, with the places below vertical prime divisors
and the restrictions of `X ⇢ Γ` to the curves missing the base locus. -/
structure PencilCurve (f : X ⟶ Spec (.of k)) [IsProper f] (F : PencilField f) where
  /-- the smooth projective curve with function field `F` -/
  Γ : Scheme.{u}
  [isIntegral : IsIntegral Γ]
  [isLocallyNoetherian : IsLocallyNoetherian Γ]
  [isNormal : IsNormal Γ]
  gΓ : Γ ⟶ Spec (.of k)
  [isProper : IsProper gΓ]
  dim_eq : topologicalKrullDim Γ = 1
  /-- the closed point of `Γ` below a vertical prime divisor -/
  pl : CodimOne X → CodimOne Γ
  pl_eq_iff : ∀ y y' : CodimOne X, pVertical f F y → pVertical f F y' →
    (pl y = pl y' ↔ pRing f F y.1 = pRing f F y'.1)
  pl_surj : ∀ t : CodimOne Γ, ∃ y : CodimOne X, pVertical f F y ∧ pl y = t
  /-- the restriction of `X ⇢ Γ` to the curve `closure {c}` (`c ∉ B`) -/
  curveMap : ∀ (c : X) (_ : IsCurvePt c) (_ : Disjoint (closure {c}) (pBase f F)), curveSch c ⟶ Γ
  curveMap_comp : ∀ (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F)),
    curveMap c hc hcB ≫ gΓ = curveι c ≫ f
  curveMap_fibre : ∀ (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F))
    (y : CodimOne X), pVertical f F y → ∀ z : curveSch c,
    (curveι c).base z ∈ pFibre f F y ↔ (curveMap c hc hcB).base z = (pl y).1
  curveMap_pullback : ∀ (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) (pBase f F))
    (y : CodimOne X), pVertical f F y → ∀ (m : ℕ) (hloc : Div.IsLocPrincipal (m • fDiv f F y)),
    ∃ hΓ : Div.IsLocPrincipal (Pi.single (pl y) (m : ℤ) : Div Γ),
      haveI := OD_isInvertibleModule hloc
      haveI := OD_isInvertibleModule hΓ
      Nonempty ((Scheme.Modules.pullback (curveι c)).obj (OD (m • fDiv f F y)) ≅
        (Scheme.Modules.pullback (curveMap c hc hcB)).obj (OD (Pi.single (pl y) (m : ℤ) : Div Γ)))

end KLOS.P648.TDeg

end
