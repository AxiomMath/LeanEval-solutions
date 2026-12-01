module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

set_option maxSynthPendingDepth 3

/-!
# An irreducible closed set of dimension `n - 1` is the closure of a codimension-one point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Bertini.Tuple

/-- An irreducible closed subset of dimension `n - 1` of an `n`-dimensional normal projective
variety is the closure of a codimension-one point (dimension formula, Stacks 0A21). -/
theorem exists_codimOne_closure_eq {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) {n : ℕ}
    (hdim : topologicalKrullDim X = n) (hn : 1 ≤ n) (Z : Set X) (hZc : IsClosed Z)
    (hZi : IsIrreducible Z) (hZd : topologicalKrullDim Z = ((n - 1 : ℕ) : WithBot ℕ∞)) :
    ∃ H : KLOS.CodimOne X, closure {H.1} = Z := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  set z : X := hZi.genericPoint with hz
  have hcl : closure ({z} : Set X) = Z := by
    have := hZi.isGenericPoint_genericPoint_closure
    rw [hZc.closure_eq] at this
    exact this
  refine ⟨⟨z, ?_⟩, hcl⟩
  letI : Algebra k (X.residueField z) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation z).hom.toAlgebra
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f z
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f z
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X f z
  rw [ringKrullDim_stalk_eq_coheight] at h2
  rw [← h1, hdim] at h2
  rw [hcl] at h3
  rw [h3] at hZd
  generalize Cardinal.toENat (Algebra.trdeg k (X.residueField z)) = t at hZd h2
  have ht : t = ((n - 1 : ℕ) : ℕ∞) := WithBot.coe_injective (by rw [hZd, WithBot.coe_natCast])
  subst ht
  have h4 : (n : ℕ∞) = ((n - 1 : ℕ) : ℕ∞) + coheight z := by exact_mod_cast h2
  generalize coheight z = c' at h4 ⊢
  induction c' using ENat.recTopCoe with
  | top => simp at h4
  | coe m =>
    have : n = n - 1 + m := by exact_mod_cast h4
    have : m = 1 := by omega
    subst this; rfl

end KLOS.Bertini.Tuple

end
