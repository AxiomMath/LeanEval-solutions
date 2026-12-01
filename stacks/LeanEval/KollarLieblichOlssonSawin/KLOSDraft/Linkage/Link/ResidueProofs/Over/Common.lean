module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.CurveDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint

set_option maxSynthPendingDepth 3

/-!
# Leaves of `exists_curve_over_residue` (book 10.2.7, 10.2.8, 10.2.9, 10.2.3)

`K = κ(p)`, `X_K = X ×_k Spec K` (`Xres`), `P = {p̃, q̃} ⊂ X_K` the two closed points `range resSec`,
`range resPt`.  The curve `W` is a general complete intersection `⋂_{i<n-1} Z(s_i)` with
`s_i ∈ V_m(P) = H⁰(X_K, L'^m ⊗ I_P)`, `L'` ample on `X_K`.  Genericity statements:
* over `K` (Bertini through points `bertini_points_ci`, + `leaf_gammaK` below);
* over `k` for the `k`-vector space `V_m(P)^{n-1}` (a `K`-space, hence a `k`-space): `leaf_closedImm`
  (the Weil-restriction dimension count 10.2.7 + 10.2.8) and `isGeneral_restrict` (Weil descent of a
  `K`-open to a `k`-open).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Link.Res

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The residue field `κ(p)` as a bare type with its field structure. -/
abbrev KK (p : X) : Type u := X.residueField p

/-- The structure map `X_K → Spec K` with `K` a bare field type (so that `NPVar`/`VP` apply). -/
def resG' (p : X) : Xres f p ⟶ Spec (.of (KK p)) := resG f p


end KLOS.Link.Res

end
