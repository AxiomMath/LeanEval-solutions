module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import Certificates.Kernel.ThCent.Consumers
public import Certificates.Kernel.ThCent.Leaf3C
public import Certificates.Kernel.ThCent.Contract
public import LeanEval.Ore.Sporadic.ThD.Rank3

/-!
# Th, Ore: bridging `3b` and `3c` (orders of the corpus elements)

The corpus gives the exact bounds `|C(zJ)| ≤ 472392` (3B) and `|C(u)| ≤ 174960` (3C) for explicit elements
of `J`.  The orders of these elements are read off from the K-class words they are conjugate to
(`conj_wit`), as for `7A` in `Contract.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CertificateChecks.KernelThCent
  CFSG.KC.Th CFSG.KC.ThCent CFSG.KC.Th.Spec CFSG.KC.Th.Spec.DceStr CFSG.KD CFSG.KD.ThCent TauCeti
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp

set_option maxRecDepth 100000

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem orderOf_z3B (z : J) (hz : 𝕄 z = pkMat W.Z3B) : orderOf z = 3 := by
  have h := Certificates.th_kernel_facts_ok
  have := h.finite
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨ψ, hψ, hx, hA, hB, hBi, hk⟩ := psi h
  obtain ⟨-, hpow, h1, -, -, -⟩ := class_T (card_P_eq h) (hKc h).le C3B.misc C3B.diff.all
    C3B.sel.all C3B.comm.all C3B.or1.all C3B.or2.all C3B.or3.all C3B.or4.all C3B.or5.all
    C3B.or6.all C3B.or7.all C3B.or8.all C3B.or9.all C3B.or10.all
  obtain ⟨c, hc⟩ := conj_wit hx hA hB hBi hk W.w3B W.d3B z hz
  rw [SemiconjBy.orderOf_eq _ hc]
  have hy3 : ψ (wval gen C3B.word) ^ 3 = 1 := by
    have e : wval gen C3B.word ^ 3 = 1 := hpow
    rw [← map_pow, e, map_one]
  have hy1 : ψ (wval gen C3B.word) ≠ 1 := by
    intro e
    have e2 : wval gen C3B.word = 1 := hψ.1 (e.trans (map_one ψ).symm)
    exact absurd (h1 e2) (by decide +kernel)
  exact orderOf_eq_prime hy3 hy1

theorem class_C' [Finite P] (hP : Nat.card P = thOrder) (hK : Nat.card K ≤ 634023936)
    {R H1 : ℕ → ℕ} {w FL CS CM : List ℕ} {o r i1 j1 Hi N1 m1 : ℕ}
    (hmisc : classMisc ThB.LT ThA.CB ThB.HB ThB.GB ThB.OB SV ThB.osh ThB.owd ThB.om ThB.NO
      w FL CS CM o r i1 j1 Hi N1 m1 = true)
    (hdiff : ∀ i < 9, diffChunk SV R H1 ThB.NO BF (psOf (wordM ThB.LT w) (Nat.sub o 1))
      (FL.map (DceS.mat ThA.CB)) i1 i = true)
    (hsel : ∀ i < 9, selChunk R ThB.NO CS i = true)
    (hcomm : ∀ i < 18, commChunk ThB.HB ThB.TB
      (mul24 (mul24 (gmN ThB.HB ThB.GB j1) (wordM ThB.LT w)) Hi) ThB.nT CM i = true) :
    wval gen w ^ o = 1 ∧ (wval gen w = 1 → r = 0) := by
  obtain ⟨-, hpow, h1, -, -, -⟩ := class_P hP hK thcDceData thcDce_chk hsh hNB hNO hnT hsv hpt
    (by rw [thcDce_LT, thcDce_CB, thcDce_HB, thcDce_GB, thcDce_OB, thcDce_osh, thcDce_owd,
      thcDce_om, thcDce_NO]; exact hmisc)
    (by rw [thcDce_NO, thcDce_LT, thcDce_CB]; exact hdiff) (by rw [thcDce_NO]; exact hsel)
    (by rw [thcDce_HB, thcDce_TB, thcDce_GB, thcDce_LT, thcDce_nT]; exact hcomm) mD
    (fun D' _ => (Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  exact ⟨hpow, h1⟩

theorem orderOf_z3C (z : J) (hz : 𝕄 z = pkMat W3.Z3C) : orderOf z = 3 := by
  have h := Certificates.th_kernel_facts_ok
  have := h.finite
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨ψ, hψ, hx, hA, hB, hBi, hk⟩ := psi h
  obtain ⟨hpow, h1⟩ := class_C' (card_P_eq h) (hKc h).le C3C.misc C3C.diff.all C3C.sel.all
    C3C.comm.all
  obtain ⟨c, hc⟩ := conj_wit hx hA hB hBi hk W3.w3C W3.d3C z hz
  rw [SemiconjBy.orderOf_eq _ hc]
  have hy3 : ψ (wval gen C3C.word) ^ 3 = 1 := by
    have e : wval gen C3C.word ^ 3 = 1 := hpow
    rw [← map_pow, e, map_one]
  have hy1 : ψ (wval gen C3C.word) ≠ 1 := by
    intro e
    have e2 : wval gen C3C.word = 1 := hψ.1 (e.trans (map_one ψ).symm)
    exact absurd (h1 e2) (by decide +kernel)
  exact orderOf_eq_prime hy3 hy1

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000 in
/-- `3b` -/
theorem rep_3b_spec : RepSpec 3 (thEquivJ.symm ThCent.zJ) := by
  have h := Certificates.th_kernel_facts_ok
  refine ⟨?_, ?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm ThCent.zJ)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using orderOf_z3B _ mat_zJ
  · have h1 := card_cent_thEquivJ (thEquivJ.symm ThCent.zJ)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_centralizer_zJ_le h
  · intro p hp
    have e : rkTab 3 = [(1, 162)] := by decide
    rw [e] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [fixRkN_one]
    exact fixRk_Z3B (by rw [MulEquiv.apply_symm_apply]; exact mat_zJ)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000 in
/-- `3c` -/
theorem rep_3c_spec : RepSpec 4 (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.I271.TabThNative.progU 22)) := by
  have h := Certificates.th_kernel_facts_ok
  refine ⟨?_, ?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.I271.TabThNative.progU 22))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using orderOf_z3C _ mat_u
  · have h1 := card_cent_thEquivJ (thEquivJ.symm (slpJ a b CFSG.HardMathSupport.Dickson.I271.TabThNative.progU 22))
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using card_centralizer_u_le h
  · intro p hp
    have e : rkTab 4 = [(1, 168)] := by decide
    rw [e] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [fixRkN_one]
    exact fixRk_Z3C (by rw [MulEquiv.apply_symm_apply]; exact mat_u)

theorem rep_3b : HasRep 3 := ⟨_, rep_3b_spec⟩

theorem rep_3c : HasRep 4 := ⟨_, rep_3c_spec⟩

end CFSG.LeanEval.Ore.ThD
