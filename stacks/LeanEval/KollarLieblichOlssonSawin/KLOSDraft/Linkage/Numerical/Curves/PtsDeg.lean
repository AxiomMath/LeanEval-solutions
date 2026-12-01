module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs

set_option maxSynthPendingDepth 3

/-!
# Total degree of a finite set of points

`ptsDeg f Z = ∑_{z ∈ Z} [κ(z) : k]` for a set `Z` of points of a `k`-scheme; `KIsoPts f Z₁ Z₂`
(bijection with `k`-isomorphic residue fields) forces `ptsDeg f Z₁ = ptsDeg f Z₂`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- `∑_{z ∈ Z} [κ(z) : k]` (junk for infinite `Z`). -/
def ptsDeg (f : X ⟶ Spec (.of k)) (Z : Set X) : ℕ :=
  ∑ᶠ z : Z, letI := residueAlgebra f z.1; Module.finrank k (X.residueField z.1)

theorem ptsDeg_eq_of_kIsoPts {f : X ⟶ Spec (.of k)} {Z₁ Z₂ : Set X} (h : KIsoPts f Z₁ Z₂) :
    ptsDeg f Z₁ = ptsDeg f Z₂ := by
  obtain ⟨β, hβ⟩ := h
  unfold ptsDeg
  rw [← finsum_comp_equiv β]
  refine finsum_congr fun z => ?_
  obtain ⟨e⟩ := hβ z
  letI := residueAlgebra f z.1
  letI := residueAlgebra f (β z).1
  exact e.toLinearEquiv.finrank_eq

end KLOS

end
