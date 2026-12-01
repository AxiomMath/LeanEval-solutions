module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.DimFormula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.DimUsc

set_option maxSynthPendingDepth 3

/-!
# N2: dimension-theory black boxes (D1–D5 of `blueprint/B-chow.md` §3)

Classical facts about schemes of finite type over a field, stated at the level of subsets of the
underlying space (irreducible closed subsets = integral closed subschemes).  All are EXTERNAL
(Stacks 02JX/0AFF, 02FZ, 0BAI, Hartshorne II.3, EGA IV 13.1.3) and are consumed by the other files
in `Chow/N2/`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- **(D2) dimension formula for a dominant morphism.**  For an irreducible closed `T ⊆ S` with
`closure (p '' T) = closure {ζ}`: `dim T = dim closure {ζ} + dim (T ∩ p⁻¹ ζ)` (generic fibre).
EXTERNAL (Stacks 02JX, 0AFF). -/
theorem dim_formula {S R : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gR] [QuasiCompact gR]
    (p : S ⟶ R) (hp : p ≫ gR = gS) {T : Set S} (hT : IsIrreducible T) (hTc : IsClosed T) (ζ : R)
    (hζ : closure (p '' T) = closure {ζ}) :
    topologicalKrullDim T =
      topologicalKrullDim (closure {ζ} : Set R) + topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set S) :=
  dim_formula_proof gS gR p hp hT hTc ζ hζ

/-- **(D3) upper semicontinuity of fibre dimension** (EGA IV 13.1.3, Stacks 02FZ), in the form
used for the minimal family: if the points `s` of a dense subset `D` of an irreducible closed `T`
lie on irreducible closed subsets of dimension `≥ d` inside their fibre, then the generic fibre has
dimension `≥ d`. EXTERNAL. -/
theorem dim_usc {S R : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gR] [QuasiCompact gR]
    (p : S ⟶ R) (hp : p ≫ gR = gS) {T : Set S} (hT : IsIrreducible T) (hTc : IsClosed T) (ζ : R)
    (hζ : closure (p '' T) = closure {ζ}) (D : Set S) (hDT : T ⊆ closure D) (hD : D ⊆ T) (d : ℕ)
    (hDd : ∀ s ∈ D, ∃ T' : Set S, IsIrreducible T' ∧ IsClosed T' ∧ s ∈ T' ∧
      T' ⊆ T ∩ p ⁻¹' {p s} ∧ (d : WithBot ℕ∞) ≤ topologicalKrullDim T') :
    (d : WithBot ℕ∞) ≤ topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set S) :=
  dim_usc_proof gS gR p hp hT hTc ζ hζ D hDT hD d hDd

end KLOS.Chow.N2

end
