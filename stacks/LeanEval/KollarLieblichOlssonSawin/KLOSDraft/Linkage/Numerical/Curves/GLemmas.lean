module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafRank

set_option maxSynthPendingDepth 3

/-!
# Lemmas for T-8.9.5 (1) ⇒ (2) on a surface (book 8.9.5; Bertini II + Serre + 8.9.3)

`X` a normal projective surface over `k` (char 0), `c i` the generic points of curves, `L` ample
with `L ~ m H`. Notation: `Nt L M := L^{⊗M}` and `Z(t)` its zero scheme.

* `Nt`, `zl`: notation for tensor powers and zero loci.  The lemmas (G0)–(GD) live in `Curves/G/*`
  (namespace `KLOS.GProofs`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- `L^{⊗ M}`. -/
abbrev Nt (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (M : ℕ) :
    X.Modules :=
  Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (M : ℤ)

/-- Zero locus of a section of `L^{⊗ M}`. -/
abbrev zl (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (M : ℕ)
    (t : Γ(Nt L M, ⊤)) : Set X :=
  ((Stacks.Chow.zeroSchemeOfSection X (Nt L M) t).support : Set X)

end KLOS

end
