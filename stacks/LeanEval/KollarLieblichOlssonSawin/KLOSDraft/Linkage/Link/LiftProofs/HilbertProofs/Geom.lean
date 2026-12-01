module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.SectionMeets
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.ChartMain

set_option maxSynthPendingDepth 3

/-!
# Affine chart of a pencil on a curve (geometric input of `exists_hilbert_member`)

`M` ample invertible on the proper variety `X`, `C ⊂ X` closed irreducible of dimension `≤ 1`, sections
`s, t` of `M` with no common zero on `C`.  The open `D(t) ⊂ X` is affine (`M` ample), so
`C ∩ D(t) = Spec B` with `B` a finitely generated `k`-domain; `ψ = s/t ∈ B` (`t` trivialises `M` on `D(t)`).
The zero locus of `s + a t` on `C` lies in `D(t)` and equals the image of `V(ψ + a) ⊂ Spec B`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.HP

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **Pencil chart.**  Besides the displayed identification of fibres, `ψ ≠ 0` (as `s` does not vanish on
all of `C`), `ψ` is a nonunit (as `s` has a zero `x ∈ C`, which lies in `D(t)`), and `dim B ≤ 1`. -/
theorem exists_pencil_chart (h : NPVar X k f) (M : X.Modules) [IsInvertibleModule X M]
    (hM : IsAmple X M) (C : Set X) (hC : IsClosed C ∧ IsIrreducible C)
    (hCdim : topologicalKrullDim C ≤ 1)
    (s t : Stacks.Bertini.globalSections k f M)
    (hbpf : ∀ x ∈ C, x ∈ Stacks.Ample.nonvanishingLocus M (secA s) ∨
      x ∈ Stacks.Ample.nonvanishingLocus M (secA t))
    (hs : ∃ x ∈ C, x ∈ Stacks.Ample.nonvanishingLocus M (secA s))
    (hz : ∃ x ∈ C, x ∉ Stacks.Ample.nonvanishingLocus M (secA s)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (ψ : B) (π : PrimeSpectrum B → X),
      ψ ≠ 0 ∧ ¬ IsUnit ψ ∧ ringKrullDim B ≤ 1 ∧
      ∀ a : k, π '' {p | ψ + algebraMap k B a ∈ p.asIdeal} =
        C ∩ (Stacks.Ample.nonvanishingLocus M (secA (s + a • t)))ᶜ :=
  exists_pencil_chart_aux h M hM C hC hCdim s t hbpf hs hz

end KLOS.Link.Lift.HP

end
