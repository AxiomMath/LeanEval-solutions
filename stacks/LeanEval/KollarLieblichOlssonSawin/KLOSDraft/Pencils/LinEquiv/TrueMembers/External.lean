module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Valuation
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.GenReducedFinite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicTransfer

set_option maxSynthPendingDepth 3

/-!
# EXTERNAL inputs for the true-member degree computation (cluster P-core)

* `finite_not_genReduced`: for a non-composite pencil (char 0) only finitely many vertical prime
  divisors fail to be generically reduced in their fibre (generic fibre of `X ⇢ C` is
  geometrically reduced: generic smoothness / book 6.1.10).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **EXTERNAL (P-core, book 6.1.10 + generic smoothness, char 0).** -/
theorem finite_not_genReduced (hX : NPVar X k f) [IsProper f] :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsNonComposite F →
      {y : CodimOne X | IsVertical F y ∧ ¬ IsGenReduced F y}.Finite := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  intro F hF _
  exact GenRed.finite_not_genReduced_aux hX F hF

open TrueMembers in
/-- **EXTERNAL (E10 for genus-`0` curves; book 6.5.3, Riemann–Roch on a conic).** For a rational
(genus `0`) pencil `F`, let `δ ∈ {1, 2}` be the least degree of a closed point of the conic. There is
an infinite set `𝒮` of places (valuation rings `R ⊂ F`) of degree `δ`, with uniformizers `π R`, such
that: (0) `π R` is a uniformizer of `R` (every nonzero `g ∈ F` is `n · π R` for every order function
`v` over `R`); (1) for `R ≠ R₀` in `𝒮` there is a non-constant `g ∈ F` with divisor `[R] - [R₀]`; (2) every
place `R'` (given by an order function `v₀` with uniformizer `π'`) is linearly equivalent to `m · [R₀]`
for some `m ≥ 1`. Divisors are read off from all order functions `v` on `K(X)` (the restriction of
`v` to `F` is `e · v_{R''}` for the place `R''` with `ringOf F v = R''`). -/
theorem exists_conic_places (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, Algebra.trdeg k F = 1 → IsRationalPencil F →
      ∃ (𝒮 : Set (Set X.functionField)) (π : Set X.functionField → X.functionField), 𝒮.Infinite ∧
        (∀ R ∈ 𝒮, R ≠ (F : Set X.functionField) ∧ π R ∈ R ∧ π R ≠ 0 ∧
          ∀ g ∈ F, g ≠ 0 → ∃ n : ℤ, ∀ v : X.functionField → ℤ, IsOrd k v → ringOf F v = R →
            v g = n * v (π R)) ∧
        ∀ R₀ ∈ 𝒮,
          (∀ R ∈ 𝒮, R ≠ R₀ → ∃ g ∈ F, g ≠ 0 ∧ Transcendental k g ∧
            ∀ v : X.functionField → ℤ, IsOrd k v →
              (ringOf F v = R → v g = v (π R)) ∧ (ringOf F v = R₀ → v g = - v (π R₀)) ∧
              (ringOf F v ≠ R → ringOf F v ≠ R₀ → v g = 0)) ∧
          (∀ π' ∈ F, π' ≠ 0 → ∀ v₀ : X.functionField → ℤ, IsOrd k v₀ → v₀ π' = 1 →
            ringOf F v₀ ≠ (F : Set X.functionField) → ringOf F v₀ ≠ R₀ →
            ∃ m : ℕ, 1 ≤ m ∧ ∃ g ∈ F, g ≠ 0 ∧ ∀ v : X.functionField → ℤ, IsOrd k v →
              (ringOf F v = ringOf F v₀ → v g = v π') ∧ (ringOf F v = R₀ → v g = - m * v (π R₀)) ∧
              (ringOf F v ≠ ringOf F v₀ → ringOf F v ≠ R₀ → v g = 0)) :=
  by
  letI := functionFieldAlgebra f
  intro F hF hrat
  haveI := hX.charZero
  exact ConicExt.conic_places_ambient hF hX.algClosed hrat

end KLOS

end
