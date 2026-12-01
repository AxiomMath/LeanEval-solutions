module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-!
# Route P on the TauCeti carriers: `ore_lie_X_routeP` for `X ∈ {G2, F4, E6, E7, E8}`, `q ≥ 7`

Transport of `routeP_adjointQuotient` along the `AdjointQuotient τ K ≃* carrier` bridges
(`Even.chevalleyBridgesAll`, valid for every characteristic).
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley

theorem commutatorSet_univ_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : commutatorSet G = Set.univ) : commutatorSet H = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  have hx : e.symm y ∈ commutatorSet G := by rw [h]; trivial
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 hx
  refine mem_commutatorSet_iff.2 ⟨e a, e b, ?_⟩
  have := congrArg e hab
  simpa [commutatorElement_def] using this

/-- A finite field with `q.card` elements. -/
theorem exists_field_card (q : TauCeti.PrimePower) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card := by
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hq : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', q.card_def]
  exact ⟨GaloisField q.p q.exponent, inferInstance, inferInstance, hq⟩

/-- Ore's conjecture for `G₂(q)` on the TauCeti carrier when `q` satisfies the route-P condition `routePGood`. -/
theorem ore_lie_G2_routeP (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : routePGood .G2 q.card) [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeP_adjointQuotient .G2 (by decide) K (hK ▸ hq))

/-- Ore's conjecture for `F₄(q)` on the TauCeti carrier when `q` satisfies the route-P condition `routePGood`. -/
theorem ore_lie_F4_routeP (q : TauCeti.PrimePower) (hv : (.F4 q : LieTypeIndex).Valid)
    (hq : routePGood .F4 q.card) [Finite (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeP_adjointQuotient .F4 (by decide) K (hK ▸ hq))

/-- Ore's conjecture for `E₆(q)` on the TauCeti carrier when `q` satisfies the route-P condition `routePGood`. -/
theorem ore_lie_E6_routeP (q : TauCeti.PrimePower) (hv : (.E6 q : LieTypeIndex).Valid)
    (hq : routePGood .E6 q.card) [Finite (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeP_adjointQuotient .E6 (by decide) K (hK ▸ hq))

/-- Ore's conjecture for `E₇(q)` on the TauCeti carrier when `q` satisfies the route-P condition `routePGood`. -/
theorem ore_lie_E7_routeP (q : TauCeti.PrimePower) (hv : (.E7 q : LieTypeIndex).Valid)
    (hq : routePGood .E7 q.card) [Finite (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeP_adjointQuotient .E7 (by decide) K (hK ▸ hq))

/-- Ore's conjecture for `E₈(q)` on the TauCeti carrier when `q` satisfies the route-P condition `routePGood`. -/
theorem ore_lie_E8_routeP (q : TauCeti.PrimePower) (hv : (.E8 q : LieTypeIndex).Valid)
    (hq : routePGood .E8 q.card) [Finite (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) = Set.univ := by
  obtain ⟨K, _, _, hK⟩ := exists_field_card q
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv K hK
  exact commutatorSet_univ_of_mulEquiv e
    (routeP_adjointQuotient .E8 (by decide) K (hK ▸ hq))

end CFSG.LeanEval.Ore.ExcSmall
