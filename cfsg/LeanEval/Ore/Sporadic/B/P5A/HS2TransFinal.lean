module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Trans20
public import CFSG.RankThree.Native.HSMcLAut
import CFSG.Certificates.Kernel.PGrpMul

/-!
# `20c` and `20d` are not conjugate in `hs100R = hs100P ⊔ ⟨U⟩`

`hs100R = ⟨U⟩ * hs100P` (`U² = 1`, `P` normalised by `U`): a conjugator is `p` or `U p`.  Case `U p`
reduces to a `P`-transporter from `20c` to `U · 20d · U`, searched with `cntKTr`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open scoped Pointwise

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

/-- packed `U · 20d · U` -/
@[expose] noncomputable def o20d_UXU : ℕ :=
  pcomp 100 7 (mask 7) (HP.F 15) (pcomp 100 7 (mask 7) o20d_X (HP.F 15))

theorem hU_perm : permB 100 7 (HP.F 15) = true := by decide +kernel

theorem o20d_UXU_perm : permB 100 7 o20d_UXU = true :=
  CFSG.KC.PGrp.permB_pcomp hw100 hU_perm (CFSG.KC.PGrp.permB_pcomp hw100 o20d_perm hU_perm)

theorem perm_o20d_UXU : permOfArr 100 (unpack 100 7 o20d_UXU) =
    hs100U * permOfArr 100 (unpack 100 7 o20d_X) * hs100U := by
  have hU : permOfArr 100 (unpack 100 7 (HP.F 15)) = hs100U := by
    rw [hs100U, hs100Arr_eq 15 (by norm_num)]
  rw [o20d_UXU, CFSG.KC.PGrp.permOfArr_pcomp hw100 hU_perm
    (CFSG.KC.PGrp.permB_pcomp hw100 o20d_perm hU_perm),
    CFSG.KC.PGrp.permOfArr_pcomp hw100 o20d_perm hU_perm, hU]
  group

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_trans_hs100P_20c_20dU : ∀ p ∈ hs100P,
    p * permOfArr 100 (unpack 100 7 o20c_X) ≠ permOfArr 100 (unpack 100 7 o20d_UXU) * p :=
  no_transporter_hs100P o20c_perm o20d_UXU_perm (rels := o20c_rels) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem hs100R_cases {c : Equiv.Perm (Fin 100)} (hc : c ∈ hs100R) :
    (∃ p ∈ hs100P, c = p) ∨ ∃ p ∈ hs100P, c = hs100U * p := by
  have hU2 : hs100U * hs100U = 1 := by rw [← sq]; exact hs100U_sq
  have hUinv : hs100U⁻¹ = hs100U := inv_eq_of_mul_eq_one_right hU2
  have hnorm : Subgroup.zpowers hs100U ≤ (Subgroup.normalizer hs100P) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro h
    refine ⟨fun hh => hs100U_conj_mem hh, fun hh => ?_⟩
    have := hs100U_conj_mem hh
    have e : hs100U * (hs100U * h * hs100U⁻¹) * hs100U⁻¹ = h := by
      rw [hUinv]; calc _ = (hs100U * hs100U) * h * (hs100U * hs100U) := by group
        _ = h := by rw [hU2]; group
    rwa [e] at this
  have hset := Subgroup.coe_mul_of_left_le_normalizer_right (Subgroup.zpowers hs100U) hs100P hnorm
  rw [sup_comm, hs100R_eq_sup] at hset
  have hc' : c ∈ (↑(Subgroup.zpowers hs100U) : Set (Equiv.Perm (Fin 100))) * (↑hs100P : Set (Equiv.Perm (Fin 100))) := by
    rw [← hset]; exact hc
  obtain ⟨u, hu, p, hp, rfl⟩ := hc'
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; refine ⟨p, hp, ?_⟩
    rw [← two_mul, zpow_mul, zpow_two, hU2, one_zpow]; simp
  · right; refine ⟨p, hp, ?_⟩
    rw [zpow_add, zpow_one, zpow_mul, zpow_two, hU2, one_zpow]; simp

theorem hs100R_not_conj_20c_20d : ∀ c ∈ hs100R,
    c * permOfArr 100 (unpack 100 7 o20c_X) * c⁻¹ ≠ permOfArr 100 (unpack 100 7 o20d_X) := by
  intro c hc hconj
  have hU2 : hs100U * hs100U = 1 := by rw [← sq]; exact hs100U_sq
  have hUinv : hs100U⁻¹ = hs100U := inv_eq_of_mul_eq_one_right hU2
  rcases hs100R_cases hc with ⟨p, hp, hcp⟩ | ⟨p, hp, hcp⟩
  all_goals rw [hcp] at hconj
  · refine no_trans_hs100P_20c_20d p hp ?_
    rw [← hconj]; group
  · refine no_trans_hs100P_20c_20dU p hp ?_
    rw [perm_o20d_UXU, ← hconj]
    simp only [mul_inv_rev, hUinv]
    have h1 : hs100U * (hs100U * p * permOfArr 100 (unpack 100 7 o20c_X) *
        (p⁻¹ * hs100U)) * hs100U * p = (hs100U * hs100U) * p * permOfArr 100 (unpack 100 7 o20c_X) *
        p⁻¹ * (hs100U * hs100U) * p := by group
    rw [h1, hU2]; group

end CFSG.LeanEval.Ore.P5A
