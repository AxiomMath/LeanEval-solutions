module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts5
public import LeanEval.Ore.Sporadic.MLoc.C5B.InstanceFinal
public import LeanEval.Ore.Sporadic.MLoc.C5B.FinalGlue
public import LeanEval.Ore.Sporadic.MLoc.L5B.FiveClass

/-!
# `Cent5BDvd` for the Monster

A non-5A element of order 5 is conjugate to a power `xFiveB ^ k` (`5 ∤ k`) hence has the same
centraliser order as `xFiveB`, namely `5^7 · 1209600` (`card_centralizer_xFiveB`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated CFSG.Open CFSG.Blueprint
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.LeanEval.Ore.M.C5B
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMFive CFSG.Monster

/-- **`Cent5BDvd`**: every non-5A element of order 5 of the Monster model has centraliser order
dividing `5^7 · 1209600`. -/
theorem cent5BDvd : Cent5BDvd := by
  intro z hz hI
  have ht5 : CFSG.LeanEval.Ore.M.Is5A CFSG.LeanEval.Ore.M.t5A :=
    CFSG.LeanEval.Ore.M.pick_spec CFSG.LeanEval.Ore.M.M_ex5A_proof
  have hnot : ¬ IsConj CFSG.LeanEval.Ore.M.t5A z := by
    intro hc
    obtain ⟨α, hα2, hαc, hinv⟩ := ht5.2
    obtain ⟨c, hc0⟩ := isConj_iff.1 hc
    refine hI ⟨c * α * c⁻¹, ?_, ?_, ?_⟩
    · rw [← hα2]; exact (MulAut.conj (c : Gmat)).orderOf_eq α
    · rw [← hαc]
      exact card_centralizer_of_isConj (isConj_iff.2 ⟨c, rfl⟩) |>.symm
    · rw [← hc0]
      calc c * α * c⁻¹ * (c * CFSG.LeanEval.Ore.M.t5A * c⁻¹) * (c * α * c⁻¹)⁻¹
          = c * (α * CFSG.LeanEval.Ore.M.t5A * α⁻¹) * c⁻¹ := by group
        _ = _ := by rw [hinv]; group
  obtain ⟨j, hj⟩ := CFSG.LeanEval.Ore.M.L5B.h5class_holds z hz hnot
  have hk : IsConj (xFiveB ^ j) z := hj
  have hk5 : ¬ 5 ∣ j := by
    intro hd
    obtain ⟨i, rfl⟩ := hd
    have h1 : xFiveB ^ (5 * i) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [h1] at hk
    have : z = 1 := isConj_one_left.1 hk.symm
    rw [this, orderOf_one] at hz
    exact absurd hz (by decide)
  have h2 := card_centralizer_of_isConj hk
  rw [centralizer_pow_eq_of_orderOf_five orderOf_xFiveB hk5, card_centralizer_xFiveB] at h2
  rw [← h2]

end CFSG.LeanEval.Ore.M.BigPair
