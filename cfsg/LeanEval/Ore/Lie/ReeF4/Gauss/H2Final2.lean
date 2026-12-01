module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Main
public import LeanEval.Ore.Lie.ReeF4.Gauss.RepCellProof

/-!
# `ree4_h2` (S2a), final form: `v β` with `β ∈ B`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.RepCell

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem ree4_h2_main (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {v β : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) (hβ : β ∈ reeBorelPart ReeTag.F4 K m)
    (h1 : v * β ≠ 1) :
    ∃ (c v' t' : reeFixed ReeTag.F4 K m) (x : Fin 12 → K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ SimpleNeU x ∧
      c * (v * β) * c⁻¹ = v' * t' * Ree4.ucElt hK x := by
  obtain ⟨s, hs, c, hc, rfl⟩ := exists_mul_of_mem_reeBorelPart (t := ReeTag.F4) (K := K) m hβ
  have hu0 : c⁻¹ * s * c ∈ reeUnipPart ReeTag.F4 K m := by
    have := conj_unip_of_torus (inv_mem hc) hs
    simpa using this
  have e : v * (s * c) = v * c * (c⁻¹ * s * c) := by group
  have h1' : v * c * (c⁻¹ * s * c) ≠ 1 := by rw [← e]; exact h1
  rw [e]
  exact ree4_h2_of_state (ree4_h2_state hm hK hv hc hu0 h1')

end CFSG.LeanEval.Ore
