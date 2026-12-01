module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveTransfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveGenericCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveRelJac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveRechart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurvePoincare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveField

set_option maxSynthPendingDepth 3

/-!
# Proof of the Lang–Néron core `exists_shiodaTate_datum_curve`

Assembly of the sub-lemmas (each in its own file, see `BLUEPRINT-LangNeron.md`):

1. `exists_genericCover` (F-a, `LangNeronCurveGenericCover.lean`): Jacobian cover of `J_K` by the
   Jacobian of a curve, spread to a `GSetting` over `U = Spec A_g`.
2. `RelJacCover.exists_of_genericCover` (F-b, `LangNeronCurveRelJac.lean`): the relative Jacobian
   `R.J/A_g` and the homomorphisms `φ, ψ` over `A_g`.
3. `RelJacCover.exists_maxPair` (G-a, `LangNeronCurveRechart.lean`): re-chart so that
   `Jbar k R.J` has a maximal constant pair.
4. `RelJacCover.poincareCompat` (G-b, `LangNeronCurvePoincare.lean`).
5. `RelJacCover.exists_datum` (G-c, `LangNeronCurveGlue.lean`): the Shioda–Tate datum of `R.J`.
6. `hasSTDatum_of_cover` (S1, `LangNeronCurveTransfer.lean`): transfer to `J` by maximality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **Shioda–Tate datum over a smooth affine curve** (core of Lang–Néron): proof of
`KLOS.Descent.exists_shiodaTate_datum_curve` (same statement) from the sorried sub-lemmas.

**Import cycle (cut).**  The former cycle (`NTD → NodesLnt → LangNeronCurve → …`) has been cut;
`LangNeronCurve.lean` imports this file and sets
`exists_shiodaTate_datum_curve := exists_shiodaTate_datum_curve_proof`.

The original docstring:  There are a finitely
generated group `Q`, a homomorphism `ψ : J(A) → Q` and `n > 0` such that `ψ y = 1` implies
`yⁿ ∈ τB(k)`.

Route (BLUEPRINT-LangNeron.md): `J_K` is a quotient of the Jacobian of a curve `Γ/K`
(`MordellWeil.exists_jacobian_surjection`) with a quasi-section; spread `Γ` to a family of curves
over a dense open of `Spec A` with a smooth projective model surface (`GSetting.exists_of_affineCurve`,
`exists_spread_curve`); the Néron–Severi / Shioda–Tate map of the model surface gives the datum for
the relative Jacobian (`G.Glue.exists_shiodaTate_data`, GGlueFinal.lean); transfer along the
surjection (quasi-section, `lam_factor`, divisibility of `B(k)`).

Reference (Shioda–Tate datum, geometric input of Lang–Néron): Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm 2; Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52 (2006). -/
theorem exists_shiodaTate_datum_curve_proof [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    [Ring.KrullDimLE 1 A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Group.FG Q) (ψ : Sections J →* Q) (n : ℕ), 0 < n ∧
      ∀ y : Sections J, ψ y = 1 →
        ∃ a : constPts B k, PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ^ n =
          traceAt B J τ a := by
  by_cases hA : IsField A
  · exact exists_shiodaTate_datum_of_isField hA J B τ hτ
  obtain ⟨X0⟩ := exists_genericCover (k := k) hA J
  obtain ⟨X1⟩ := RelJacCover.exists_of_genericCover X0
  obtain ⟨X, B₁, _, _, τ₁, hτ₁⟩ := RelJacCover.exists_maxPair X1
  haveI : Nonempty (Localization.Away X.g →ₐ[k] k) := by
    obtain ⟨ρ⟩ := exists_algHom_of_finiteType k (Localization.Away X.g)
    exact ⟨ρ⟩
  obtain ⟨B', _, τ', hmax', hd⟩ := X.exists_datum B₁ τ₁ hτ₁ (X.poincareCompat)
  exact hasSTDatum_of_cover J B τ hτ X.g X.hg X.R.J X.φ X.m X.hm X.hqs B' τ' hmax' hd

end KLOS.Descent

end
