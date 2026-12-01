module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Residue

set_option maxSynthPendingDepth 3

/-!
# Dimension of a prime divisor (helper for `topologicalKrullDim_PD`)

For an `n`-dimensional `NPVar` and a codimension-one point `H`, `dim (closure {H}) = n - 1`
(Stacks 0A21: dimension formula at a point).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.TransvProofs

theorem aux_enat (t : ℕ∞) (n : ℕ)
    (h2 : (n : WithBot ℕ∞) = (t : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞)) :
    (t : WithBot ℕ∞) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  have h4 : t + 1 = (n : ℕ∞) := by
    have : ((t + 1 : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast] at h2
      simpa using h2.symm
    exact_mod_cast this
  have ht : t ≠ ⊤ := by
    rintro rfl
    simp at h4
  lift t to ℕ using ht
  have : t + 1 = n := by exact_mod_cast h4
  have : t = n - 1 := by omega
  subst this
  rfl

theorem dim_closure_of_coheight_one {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [IrreducibleSpace X] [LocallyOfFiniteType f] {n : ℕ}
    (hn : topologicalKrullDim X = n) {x : X} (hx : coheight x = 1) :
    topologicalKrullDim (closure ({x} : Set X)) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X f x
  rw [ringKrullDim_stalk_eq_coheight, hx] at h2
  rw [h3]
  rw [← h1, hn] at h2
  exact aux_enat _ n h2

end KLOS.Link.TransvProofs

end
