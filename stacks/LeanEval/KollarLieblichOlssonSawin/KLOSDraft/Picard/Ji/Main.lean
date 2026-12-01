module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Geometry
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism

set_option maxSynthPendingDepth 3

/-!
# Ji's resolution-free Lefschetz theorem for class groups (stub; see `blueprint/B-ji.md`)

Lena Ji, arXiv 2107.12962, Thm 3.1 / Cor 3.10: for `X` normal projective over a field of
characteristic `0` and a linear system `V` as in `lefschetz_cl_hypersurface`, there is a
**Zariski-dense** (not nec. open) set of `s ∈ V` with `Cl(X) → Cl(Z(s))` of torsion kernel,
*without* resolution of singularities.  This replaces `rs06_algClosed`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- `L₀` is very ample over `k`: finitely many global sections generate `L₀` and the induced
morphism `X ⟶ ℙᴺ_k` is a closed immersion. -/
def IsVeryAmpleModule (f : X ⟶ Spec (.of k)) (L₀ : X.Modules)
    [IsInvertibleModule X L₀] : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → Γ(L₀, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s),
    IsClosedImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)

-- The main theorem `lefschetz_cl_hypersurface_dense` is `Ji.lefschetz_cl_hypersurface_dense_of_ntd`
-- (`Ji/DescentNTD.lean`; `Main.lean` cannot import it).

end KLOS.Ji

end
