module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

set_option maxSynthPendingDepth 3

/-!
# N2: (D1) prime divisors have dimension `d`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- **(D1) prime divisors have dimension `d`.**  In a normal projective variety of dimension
`d + 1`, the closure of a codimension-one point has dimension `d`. -/
theorem dim_closure_codimOne {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {d : ℕ}
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (j : CodimOne X) :
    topologicalKrullDim (closure {j.1} : Set X) = d := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := (hX.isProper).toLocallyOfFiniteType
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f j.1
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f j.1
  have h3 := ringKrullDim_stalk_eq_coheight j.1
  have hc : coheight j.1 = 1 := j.2
  rw [hdX, h2, h3, hc] at h1
  rw [dim_closure_singleton f j.1]
  change ((d + 1 : ℕ) : WithBot ℕ∞) = (trdegAt f j.1 : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) at h1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (trdegAt_lt_top f j.1).ne
  rw [← hn] at h1 ⊢
  have h4 : ((d + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [h1]; push_cast; rfl
  have h5 : d + 1 = n + 1 := by exact_mod_cast h4
  have h6 : n = d := by omega
  rw [h6]; rfl

end KLOS.Chow.N2

end
