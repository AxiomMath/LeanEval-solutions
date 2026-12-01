module

public import LeanEval.Ore.Lie.TwistedE6.G.Base
public import LeanEval.Ore.Lie.TwistedE6.G.Prop
public import LeanEval.Ore.Lie.TwistedE6.G.BigCellInst
public import LeanEval.Ore.Lie.TwistedE6.G.DirtStub

/-!
# ²E₆ item I3: `e6t_inv0` from the big cell (A), the base case (B) and propagation (C)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem tor_le_hge0 : Tor hθ ≤ Hge hθ 0 := by
  refine iSup_le fun j => ?_
  exact le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .F4)) (_ : 0 ≤ l.val) =>
    Subgroup.closure (Set.range (tt hθ l))) j (Nat.zero_le _) le_rfl

/-- **Item I3.** Conjugation of a non-central element into the big-cell state with all four
simple coordinates nonzero. -/
theorem e6t_inv0 (hq : q0E6 ≤ Nat.card (fixedFieldE6 θ))
    (hFr : ∀ c, θ c = c ^ Nat.card (fixedFieldE6 θ))
    (hcard : Nat.card k = Nat.card (fixedFieldE6 θ) ^ 2) (g : fixedGroup k θ)
    (hg : g ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ kk ∈ (e6tCore hθ (badE6 θ)).Adj, ∃ V T U : fixedGroup k θ,
      kk * g * kk⁻¹ = V * T * U ∧ Inv (e6tCore hθ (badE6 θ)) 0 V T U := by
  have hq5 : 5 ≤ Nat.card (fixedFieldE6 θ) := hq
  obtain ⟨k1, V1, T1, U1, e1, hV1, hT1, hU1⟩ := e6t_bigcell hθ hq5 g
  have hnc : V1 * T1 * U1 ∉ Subgroup.center (fixedGroup k θ) := by
    rw [← e1]
    intro h
    apply hg
    have := Subgroup.Normal.conj_mem
      (inferInstance : (Subgroup.center (fixedGroup k θ)).Normal) _ h k1⁻¹
    simpa [mul_assoc] using this
  obtain ⟨k2, V2, T2, U2, j, e2, hV2, hT2, hU2, b, hb, hC⟩ :=
    e6t_base hθ (bad := badE6 θ) hq5 hFr hcard hV1 hT1 hU1 hnc
  obtain ⟨k3, V3, T3, U3, e3, hV3, hT3, hU3, hall⟩ :=
    e6t_prop hθ (bad := badE6 θ) hq5 hFr hcard hV2 hT2 hU2 hb hC
  refine ⟨k3 * k2 * k1, Subgroup.mem_top _, V3, T3, U3, ?_, hV3, tor_le_hge0 hθ hT3, hU3,
    fun k' _ => hall k'⟩
  rw [← e3, ← e2, ← e1]; group

end CFSG.LeanEval.Ore.TwistedE6Core
