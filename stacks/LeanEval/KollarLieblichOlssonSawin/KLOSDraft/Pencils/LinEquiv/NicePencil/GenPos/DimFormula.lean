module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.Coheight

set_option maxSynthPendingDepth 3

/-!
# Dimension of the closure of a codimension-one point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.NicePencil.GenPos

/-- `dim closure {y} = n - 1` for a codimension-one point of an `n`-dimensional variety. -/
theorem topologicalKrullDim_closure_codimOne {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {n : ℕ} (hdim : topologicalKrullDim X = n)
    (y : CodimOne X) :
    topologicalKrullDim (closure ({y.1} : Set X)) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI : Algebra k (X.residueField y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y.1).hom.toAlgebra
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f y.1
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f y.1
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X f y.1
  rw [ringKrullDim_stalk_eq_coheight, y.2] at h2
  rw [← h1, hdim] at h2
  rw [h3]
  generalize Cardinal.toENat (Algebra.trdeg k (X.residueField y.1)) = t at h2 ⊢
  have hn : (n : WithBot ℕ∞) = (t : WithBot ℕ∞) + 1 := by simpa using h2
  have hn' : (n : ℕ∞) = t + 1 := by exact_mod_cast hn
  have ht : t ≠ ⊤ := by
    intro ht; rw [ht] at hn'; simp at hn'
  lift t to ℕ using ht
  have : n = t + 1 := by exact_mod_cast hn'
  subst this
  simp

end KLOS.NicePencil.GenPos

end
