module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAbstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueTorsion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveProof

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron over a smooth affine curve (hfg form)

For `k` algebraically closed of characteristic `0`, `A` a smooth `k`-domain of dimension `≤ 1`,
`J` an abelian scheme over `Spec A` and `(B, τ)` a maximal constant pair (`IsMaxConstantPair'`):
`J(A) = τB(k) · ⟨G⟩` for a finite set `G` of sections (Lang–Néron: `J(K)/τB(k)` is finitely
generated, `K = Frac A`; Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm. 2; Conrad,
*Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Thm. 2.1).

The proof is `Glue.hfg_of_shiodaTate` (abstract finite-generation argument, sorry-free) applied to a
**Shioda–Tate datum** `(Q, ψ, n)` — a homomorphism `ψ : J(A) → Q` to a finitely generated group whose
kernel is `τB(k)` up to `n`-th powers — together with finiteness of `n`-torsion sections
(`torsion_sections_finite_proof`).  The existence of the datum, `exists_shiodaTate_datum_curve`, is
the mathematical core; see `BLUEPRINT-LangNeron.md` (problem folder) for its decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **Shioda–Tate datum over a smooth affine curve** (core of Lang–Néron).  There are a finitely
generated group `Q`, a homomorphism `ψ : J(A) → Q` and `n > 0` such that `ψ y = 1` implies
`yⁿ ∈ τB(k)`.

Route (BLUEPRINT-LangNeron.md): `J_K` is a quotient of the Jacobian of a curve `Γ/K`
(`MordellWeil.exists_jacobian_surjection`) with a quasi-section; spread `Γ` to a family of curves
over a dense open of `Spec A` with a smooth projective model surface (`GSetting.exists_of_affineCurve`,
`exists_spread_curve`); the Néron–Severi / Shioda–Tate map of the model surface gives the datum for
the relative Jacobian (`G.Glue.exists_shiodaTate_data`, GGlueFinal.lean); transfer along the
surjection (quasi-section, `lam_factor`, divisibility of `B(k)`). -/
theorem exists_shiodaTate_datum_curve [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    [Ring.KrullDimLE 1 A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Group.FG Q) (ψ : Sections J →* Q) (n : ℕ), 0 < n ∧
      ∀ y : Sections J, ψ y = 1 →
        ∃ a : constPts B k, PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ^ n =
          traceAt B J τ a :=
  exists_shiodaTate_datum_curve_proof J B τ hτ

/-- **Lang–Néron over a smooth affine curve**, `hfg` form: `J(A) = τB(k) · ⟨G⟩`, `G` finite.

Here `k` is algebraically closed of characteristic `0`, `A` is a smooth affine `k`-curve, `J/A` an abelian scheme and `(B, τ)` a maximal constant pair (Chow `K/k`-trace).  Reference: Lang, *Fundamentals of Diophantine Geometry*, Ch. 6, Thm 2; Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52 (2006). -/
theorem lang_neron_hfg_curve [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    [Ring.KrullDimLE 1 A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ) :
    ∃ G : Finset (Sections J), ∀ s : Sections J, ∃ a : constPts B k,
      ∃ g ∈ Subgroup.closure (G : Set _),
        PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) s =
          traceAt B J τ a * PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) g := by
  obtain ⟨Q, _, _, ψ, n, hn, hker⟩ := exists_shiodaTate_datum_curve J B τ hτ
  exact Glue.hfg_of_shiodaTate J B τ hτ ψ n hn hker
    (Glue.torsion_sections_finite_ofSection (k := k) J n hn)

end KLOS.Descent

end
