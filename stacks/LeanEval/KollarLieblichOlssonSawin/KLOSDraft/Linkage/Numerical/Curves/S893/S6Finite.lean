module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S6Proofs.Line
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S6Proofs.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S6Proofs.Nonreg

set_option maxSynthPendingDepth 3

/-!
# S6: finiteness facts and closed points of the affine line
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

/-- A proper `k`-scheme has finitely many irreducible components (it is noetherian). -/
theorem finite_genericPoints [IsProper fC] : {c : C | coheight c = 0}.Finite :=
  finite_genericPoints' (fC := fC)

/-- The non-regular locus of a reduced proper curve over a field of char 0 is finite: it is
closed (excellence), contains no generic point of a component (reducedness: those local rings
are fields), and each component is one-dimensional. -/
theorem finite_nonreg [CharZero k] [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1) : {x : C | ¬ IsRegPt x}.Finite :=
  finite_nonreg' (fC := fC) hcurve

/-- The closed points of `𝔸¹_k` are the `V(q)` for `q` irreducible. -/
theorem exists_irreducible_of_isClosed (t : AffLine k) (ht : IsClosed ({t} : Set (AffLine k))) :
    ∃ (q : k[X]) (hq : Irreducible q), t = AffLine.pt q hq :=
  exists_irreducible_of_isClosed' t ht

end KLOS.S893

end
