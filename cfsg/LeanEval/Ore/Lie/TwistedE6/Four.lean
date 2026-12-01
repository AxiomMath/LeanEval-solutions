module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.EllersGordeev
public import LeanEval.Ore.Lie.TwistedE6.G.Bridge
public import LeanEval.Ore.Lie.TwistedE6.G.FixedCard
public import LeanEval.Ore.Lie.TwistedE6.G.Four0

/-!
# ²E6(4) : assembly (piece of `twistedE6_tiny`, `q = 4`)

Node 0 (²A₅ = SU₆(4)): from `four0_datum` (sorried, `G/FourWire.lean`) via `rg0_node0`.
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.E6T CFSG.LeanEval.Ore.TwistedE6Core
  CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

theorem twistedE6_four (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid)
    (hq : q.p ^ q.exponent = 4)
    [Finite (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)] [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) = Set.univ := by
  obtain ⟨k, _, _, θ, hθ, hk, hFr, π, hπ⟩ := e6t_bridge q hv
  have hqc : q.card = 4 := by rw [PrimePower.card_def]; exact hq
  rw [hqc] at hk hFr
  have hfix : Nat.card (fixedFieldE6 θ) = 4 :=
    card_eqLocusField_eq (by norm_num) hk hFr
  haveI : Finite (fixedFieldE6 θ) := Subtype.finite
  have h3 : ∀ j, 3 ≤ Nat.card (Apar θ j) := by
    have hle : Nat.card (fixedFieldE6 θ) ≤ Nat.card k :=
      Nat.card_le_card_of_injective (fun x : fixedFieldE6 θ => (x : k)) Subtype.val_injective
    intro j
    match j with
    | ⟨0, _⟩ => exact le_trans (by norm_num) (hfix ▸ hle)
    | ⟨1, _⟩ => exact le_trans (by norm_num) (hfix ▸ hle)
    | ⟨2, _⟩ => exact le_trans (by norm_num) hfix.ge
    | ⟨3, _⟩ => exact le_trans (by norm_num) hfix.ge
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨g, rfl⟩ := hπ c
  have hg : g ∈ commutatorSet (fixedGroup k θ) := rg0_node0 hk hFr hθ h3 g
  obtain ⟨a, b, hab⟩ := hg
  exact ⟨π a, π b, by rw [← hab]; simp⟩

end CFSG.LeanEval.Ore
