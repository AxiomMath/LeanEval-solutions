module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Structure
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DecompBad
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0

/-! # GENS: the three zones of `K` (NS12 Thm `gens`: `D = K ∩ G^{(4)}G₁`, `E = K ∩ G₁`)

For `K ⊴ G`, `K ≤ G₀` there are normal `E ≤ D ≤ K` such that
* `K/D` has a good chief series (in fact abelian: `K/D` is soluble),
* `D/E` is a product of bad minimal normal subgroups of `G/E` (semisimple part of `G^{(ℓ)}G₁/G₁`
  inside `K`; uses `OutDerivedBound`, NS12 Remarks (vi), (vii)),
* `E` has a good chief series (`E ≤ G₁ = ⋂ C_G(bad chief factors)` has no bad chief factors:
  a bad chief factor inside `G₁` would be centralized by itself, hence abelian).
Paper: `~/papers/NS12.tex`, Remarks (vi)–(viii), proof of Prop `D-lifting`, proof of Thm `gens`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem exists_decomp (hO : NikolovSegal.OutDerivedBound.{u}) {G : Type u} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : K ≤ finG0 G) :
    ∃ (D E : Subgroup G) (_ : D.Normal) (_ : E.Normal), E ≤ D ∧ D ≤ K ∧
      GoodChain (G ⧸ D) (K.map (QuotientGroup.mk' D)) ∧
      BadProd (D.map (QuotientGroup.mk' E)) ∧ GoodChain G E := by
  obtain ⟨ℓ, hℓ⟩ := badProd_core hO
  have hDn : (K ⊓ (derivedSeries G ℓ ⊔ G1 G)).Normal := inferInstance
  have hEn : (K ⊓ G1 G).Normal := inferInstance
  refine ⟨K ⊓ (derivedSeries G ℓ ⊔ G1 G), K ⊓ G1 G, hDn, hEn,
    inf_le_inf_left K le_sup_right, inf_le_left, ?_, hℓ G K hK, ?_⟩
  · exact (gch_of_derivedSeries K _ inf_le_left ℓ
      (le_inf inf_le_left (inf_le_right.trans le_sup_left))).goodChain hDn
  · exact goodChain_of_le_G1 _ inf_le_right

end NikolovSegal.RelComm
