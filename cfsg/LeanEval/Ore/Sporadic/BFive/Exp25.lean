module

public import LeanEval.Ore.Sporadic.BFive.Main

/-!
# The Sylow 5-subgroup of the Baby Monster has exponent 25

Kernel-checked (`decide +kernel`, 16 chunks) verification that `y^25 = 1` for all `15625` elements
of the pc model of `P` (`exp_all`), transported to `B_five_exp`: every 5-element `s` of `B` satisfies
`s ^ 25 = 1` (by Sylow conjugacy into `P`).
-/

public section

namespace CFSG.KC.BM.PcFive

/-- Check `y ^ 25 = 1` in the pc model for the `n` indices `lo, …, lo+n-1`. -/
@[expose] def expOK (lo n : ℕ) : Bool :=
  allBelow (fun t => (powV (dec (lo + t)) 25).beq V6.one) n

theorem exp_chunk0 : expOK 0 1000 = true := by decide +kernel
theorem exp_chunk1 : expOK 1000 1000 = true := by decide +kernel
theorem exp_chunk2 : expOK 2000 1000 = true := by decide +kernel
theorem exp_chunk3 : expOK 3000 1000 = true := by decide +kernel
theorem exp_chunk4 : expOK 4000 1000 = true := by decide +kernel
theorem exp_chunk5 : expOK 5000 1000 = true := by decide +kernel
theorem exp_chunk6 : expOK 6000 1000 = true := by decide +kernel
theorem exp_chunk7 : expOK 7000 1000 = true := by decide +kernel
theorem exp_chunk8 : expOK 8000 1000 = true := by decide +kernel
theorem exp_chunk9 : expOK 9000 1000 = true := by decide +kernel
theorem exp_chunk10 : expOK 10000 1000 = true := by decide +kernel
theorem exp_chunk11 : expOK 11000 1000 = true := by decide +kernel
theorem exp_chunk12 : expOK 12000 1000 = true := by decide +kernel
theorem exp_chunk13 : expOK 13000 1000 = true := by decide +kernel
theorem exp_chunk14 : expOK 14000 1000 = true := by decide +kernel
theorem exp_chunk15 : expOK 15000 625 = true := by decide +kernel

/-- Extract one row from a verified exponent chunk. -/
theorem exp_chunk_row {lo n : ℕ} (h : expOK lo n = true) (i : ℕ) (h1 : lo ≤ i) (h2 : i < lo + n) :
    powV (dec i) 25 = V6.one := by
  have := allBelow_spec h (i - lo) (by omega)
  rw [show lo + (i - lo) = i by omega] at this
  exact V6.beq_eq this

/-- Every element of the pc model of `P` has `y ^ 25 = 1`. -/
theorem exp_all : ∀ i < 15625, powV (dec i) 25 = V6.one := by
  intro i hi
  have hr : i / 1000 < 16 := by omega
  have : ∀ j, j < 16 → i / 1000 = j → powV (dec i) 25 = V6.one := by
    intro j hj hij
    interval_cases j
    · exact exp_chunk_row exp_chunk0 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk1 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk2 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk3 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk4 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk5 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk6 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk7 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk8 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk9 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk10 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk11 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk12 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk13 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk14 i (by omega) (by omega)
    · exact exp_chunk_row exp_chunk15 i (by omega) (by omega)
  exact this _ hr rfl

end CFSG.KC.BM.PcFive

namespace CFSG.LeanEval.Ore.BFive

open CFSG.KC.BM.PcFive CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.Monster.B.Pinned

/-- the Sylow 5-subgroup of `B` has exponent 25, hence so does every 5-element of `B`. -/
theorem B_five_exp {s : B} (hs : ∃ k : ℕ, orderOf s = 5 ^ k) : s ^ 25 = 1 := by
  obtain ⟨R, F⟩ := Certificates.certificate13625
  obtain ⟨-, hφ⟩ := Certificates.certificate13624
  have hfin : Finite B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  have hcard : Nat.card B = 5 ^ 6 * 265906014798491276235365154816 := by
    rw [CFSG.RankThree.OddKernel.card_B_eq]
    norm_num
  have hm : ¬ 5 ∣ 265906014798491276235365154816 := by norm_num
  obtain ⟨k, hk⟩ := hs
  have hpg : IsPGroup 5 (Subgroup.zpowers s) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  obtain ⟨g, hg⟩ := CFSG.LeanEval.Ore.exists_conj_mem_of_isPGroup (by norm_num) _
    (card_P R.pcHyp R.z1) hcard hm hpg
  obtain ⟨i, hi, hie⟩ := mem_P_psi R.pcHyp hφ hg
  have h25 : (g⁻¹ * s * g) ^ 25 = 1 := by
    rw [← hie, R.pcHyp.psi_pow hφ (dec_red i) 25, exp_all i hi, psi_one]
  have e : (g⁻¹ * s * g) ^ 25 = g⁻¹ * s ^ 25 * g := by
    have := conj_pow (a := g⁻¹) (b := s) (i := 25)
    simpa using this
  rw [e] at h25
  have : s ^ 25 = g * (g⁻¹ * s ^ 25 * g) * g⁻¹ := by group
  rw [this, h25]
  group

end CFSG.LeanEval.Ore.BFive
