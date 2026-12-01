module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseAd1
public import LeanEval.Ore.Lie.F4.GaussH2Lvl
public import LeanEval.Ore.Lie.F4.GaussCoord

/-!
# ²E₆ base case (I3-base, adjoint route), layer Ad2: `Pos` raises, `Neg` lowers, two-level versions
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Isogeny
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem adjPsi_eq (U : fixedGroup k θ) : adjPsi k (U : e6Data_valid.minGroup k) = e6IsogenyFixed θ U := rfl

theorem pos_image_mem {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) :
    e6IsogenyFixed θ U ∈ posUnipotent .E6 k := by
  have hU' : U ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ 0 < ht β}, twistedRootGroup k θ β := by
    unfold Pos at hU
    unfold CFSG.LieType.Steinberg.posUnipotent at hU
    rw [twisted_setOf_pos_eq] at hU
    exact hU
  exact image_mem_rootSpan (θ := θ) (fun β => 0 < ht β) {α | IsRoot .E6 α ∧ 0 < height α}
    (fun γ hγ hQ => ⟨hγ, by have := hQ; rw [ht_proj] at this; exact this⟩) hU'

theorem neg_image_mem {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) :
    e6IsogenyFixed θ V ∈ negUnipotent .E6 k := by
  have hV' : V ∈ ⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ ht β < 0}, twistedRootGroup k θ β := by
    unfold Neg at hV
    unfold CFSG.LieType.Steinberg.negUnipotent at hV
    rw [twisted_setOf_neg_eq] at hV
    exact hV
  exact image_mem_rootSpan (θ := θ) (fun β => ht β < 0) {α | IsRoot .E6 α ∧ height α < 0}
    (fun γ hγ hQ => ⟨hγ, by have := hQ; rw [ht_proj] at this; exact this⟩) hV'

/-- `Pos` raises the height grading by at least one -/
theorem tw_raises_one {U : fixedGroup k θ} (hU : U ∈ Pos (θ := θ)) : RaisesHt 1 (tM U - 1) :=
  raisesHt_one_of_pos (pos_image_mem hU)

/-- `Neg` lowers the height grading by at least one -/
theorem tw_lowers_one {V : fixedGroup k θ} (hV : V ∈ Neg (θ := θ)) : LowersHt 1 (tM V - 1) :=
  lowersHt_one_of_neg (neg_image_mem hV)

end CFSG.LeanEval.Ore.TwistedE6Core
