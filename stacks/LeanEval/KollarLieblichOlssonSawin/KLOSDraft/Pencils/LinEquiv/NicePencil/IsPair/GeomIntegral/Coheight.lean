module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.CodimOne
import StacksFrontier.Topology.Dimension.Euclidean

set_option maxSynthPendingDepth 3

/-!
# A closed point of an `n`-dimensional variety has coheight `n`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.NicePencil.IsPairProof

theorem coheight_closedPoint {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) {n : ℕ} (hdim : topologicalKrullDim X = n) (x : X)
    (hx : IsClosed ({x} : Set X)) : Order.coheight x = n := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X f x
  rw [ringKrullDim_stalk_eq_coheight] at h2
  rw [← h1, hdim] at h2
  rw [hx.closure_eq] at h3
  have h0 : topologicalKrullDim ({x} : Set X) = 0 := by
    haveI : Unique ({x} : Set X) := Set.uniqueSingleton x
    exact topologicalKrullDim_eq_zero_of_t2Space _
  rw [h0] at h3
  generalize Cardinal.toENat (Algebra.trdeg k (X.residueField x)) = t at h3 h2
  have ht : t = 0 := by
    have : ((0 : ℕ∞) : WithBot ℕ∞) = (t : WithBot ℕ∞) := by simpa using h3
    exact (WithBot.coe_injective this).symm
  subst ht
  have h4 : ((coheight x : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by simpa using h2.symm
  exact WithBot.coe_injective h4

end KLOS.NicePencil.IsPairProof

end
