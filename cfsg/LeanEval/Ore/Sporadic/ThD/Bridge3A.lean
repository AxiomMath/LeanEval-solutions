module

public import LeanEval.Ore.Sporadic.ThD.Bridge3
public import LeanEval.Ore.Sporadic.ThK.Cent3A
public import LeanEval.Ore.Sporadic.ThD.Rank3

/-!
# Th, Ore: class `3a`

The element `slpJ a b prog3 11` has matrix `pkMat W.Z3A`; its order is read off from the `C3A` word and its
centraliser is bounded by the exact `K27 + K7 + K8` fusion bound `card_centralizer_z3A_le_exact` (s-Th-K).
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CertificateChecks.KernelThCent
  CFSG.KC.Th CFSG.KC.ThCent CFSG.KC.Th.Spec CFSG.KC.Th.Spec.DceStr CFSG.KD CFSG.KD.ThCent TauCeti
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp

set_option maxRecDepth 100000

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem orderOf_z3A (z : J) (hz : 𝕄 z = pkMat W.Z3A) : orderOf z = 3 := by
  have h := Certificates.th_kernel_facts_ok
  have := h.finite
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨ψ, hψ, hx, hA, hB, hBi, hk⟩ := psi h
  obtain ⟨-, hpow, h1, -, -, -⟩ := class_T (card_P_eq h) (hKc h).le C3A.misc C3A.diff.all
    C3A.sel.all C3A.comm.all C3A.or1.all C3A.or2.all C3A.or3.all C3A.or4.all
    C3A.or5.all C3A.or6.all C3A.or7.all C3A.or8.all C3A.or9.all C3A.or10.all
  obtain ⟨c, hc⟩ := conj_wit hx hA hB hBi hk W.w3A W.d3A z hz
  rw [SemiconjBy.orderOf_eq _ hc]
  have hy3 : ψ (wval gen C3A.word) ^ 3 = 1 := by
    have e : wval gen C3A.word ^ 3 = 1 := hpow
    rw [← map_pow, e, map_one]
  have hy1 : ψ (wval gen C3A.word) ≠ 1 := by
    intro e
    have e2 : wval gen C3A.word = 1 := hψ.1 (e.trans (map_one ψ).symm)
    exact absurd (h1 e2) (by decide +kernel)
  exact orderOf_eq_prime hy3 hy1

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000 in
/-- `3a` -/
theorem rep_3a_spec : RepSpec 2 (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.Sec6.Up34Th.ThThreeNative.prog3 11)) := by
  have h := Certificates.th_kernel_facts_ok
  refine ⟨?_, ?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.Sec6.Up34Th.ThThreeNative.prog3 11))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using orderOf_z3A _ mat_s3
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.Sec6.Up34Th.ThThreeNative.prog3 11))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_centralizer_z3A_le_exact h _ mat_s3
  · intro p hp
    have e : rkTab 2 = [(1, 156)] := by decide
    rw [e] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [fixRkN_one]
    exact fixRk_Z3A (by rw [MulEquiv.apply_symm_apply]; exact mat_s3)

theorem rep_3a : HasRep 2 := ⟨_, rep_3a_spec⟩

end CFSG.LeanEval.Ore.ThD
