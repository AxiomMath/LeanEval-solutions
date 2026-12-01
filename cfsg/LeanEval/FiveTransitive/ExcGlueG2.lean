module

public import LeanEval.FiveTransitive.LieExc
public import LeanEval.FiveTransitive.LiePPrime
public import LeanEval.FiveTransitive.G2RadFinal
public import LeanEval.FiveTransitive.ExcNumeric
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- Generic field/adjoint-group model for an untwisted exceptional family: a finite field `K`
of order `q.card` and characteristic `q.p` with `adjointGroup τ K ≃* (lie ⟨c q, hv⟩).Group`. -/
theorem exists_adjoint_equiv {τ : Tag} {c : TauCeti.PrimePower → TauCeti.LieTypeIndex}
    (hB : CFSG.TauCetiBridge.Even.UntwistedBridgeAll τ c) (q : TauCeti.PrimePower)
    (hv : (c q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧ CharP K q.p ∧
      Nonempty (↥(adjointGroup τ K) ≃* (TauCeti.CFSGIndex.lie ⟨c q, hv⟩).Group) := by
  obtain ⟨K, _, _, hK, hc, ⟨e⟩⟩ :=
    CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup hB q hv
  exact ⟨K, inferInstance, inferInstance, hK, hc, ⟨e.symm⟩⟩

theorem exists_adjoint_equiv_G2 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧ CharP K q.p ∧
      Nonempty (↥(adjointGroup Tag.G2 K) ≃*
        (TauCeti.CFSGIndex.lie ⟨.G2 q, hv⟩).Group) :=
  exists_adjoint_equiv CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv

/-- Orbit-size bound transported to a transitive faithful action of a group `N` that is
isomorphic to `adjointGroup Tag.G2 K`, `char K ≠ 3`. -/
theorem card_ge_of_g2_equiv {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Fintype K] (h3 : ringChar K ≠ 3)
    (ψ : adjointGroup Tag.G2 K →* Perm X) (hinj : Function.Injective ψ)
    (htr : ∀ x y : X, ∃ g : adjointGroup Tag.G2 K, ψ g x = y) :
    Fintype.card K ^ 3 ≤ Fintype.card X := by
  classical
  letI : MulAction (adjointGroup Tag.G2 K) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := g2_orbit_ge' (F := K) h3 (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (adjointGroup Tag.G2 K) y).ncard ≤ (Set.univ : Set X).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

end CFSG.Applications.LeanEval.FiveTransitive
