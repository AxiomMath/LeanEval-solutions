module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.P3A.RegsPre
public import LeanEval.Ore.Sporadic.B.P3A.S0W
public import LeanEval.Ore.Sporadic.B.P3A.S0C

/-!
# Facts about `s0 = reg 37`

`reg 37` has order 3, and `gC = reg 110`, `gD = reg 161` commute with it (`gC ≠ 1`),
verified on the `4370 × 4370` matrices over `ZMod 2` by kernel-checked strip certificates.

The registers are obtained from the first 157 instructions of `prog` only
(`B/P3A/RegsPre.lean`): in `prog`, registers `37`, `110`, `161` are written exactly once, so the
full register-file certificate `B/P3A/Regs.lean` is not needed.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.Monster.B CFSG.Monster.B.Pinned
  CFSG.Monster.B.Primes.Native

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- the elements of the program (same definition as `P3A.reg` of `B/P3A/Fact.lean`) -/
@[expose] noncomputable def regS (k : ℕ) : CFSG.Blueprint.NativeSporadic.B :=
  CFSG.Monster.B.Pinned.runG prog CFSG.Monster.B.bA₁ CFSG.Monster.B.bA₂ k

/-- the output register of an instruction -/
@[expose] def insOut : Ins → ℕ
  | .mu _ _ k => k
  | .iv _ k => k
  | .pwr _ _ k => k

theorem foldl_insStepG_of_ne {G : Type*} [Group G] (k : ℕ) :
    ∀ (l : List Ins) (r : ℕ → G), (∀ i ∈ l, insOut i ≠ k) → l.foldl insStepG r k = r k
  | [], r, _ => rfl
  | i :: l, r, h => by
    rw [List.foldl_cons, foldl_insStepG_of_ne k l _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    have := h i List.mem_cons_self
    cases i <;> simp_all [insStepG, insOut, Function.update_of_ne, Ne.symm]

theorem prog_eq : prog = progPre ++ prog.drop 157 := by
  have : prog.take 157 = progPre := rfl
  rw [← this]; exact (List.take_append_drop 157 prog).symm

theorem runG_prog_eq {k : ℕ} (hk : ∀ i ∈ prog.drop 157, insOut i ≠ k) :
    runG prog bA₁ bA₂ k = runG progPre bA₁ bA₂ k := by
  conv_lhs => rw [prog_eq]
  unfold runG
  rw [List.foldl_append, foldl_insStepG_of_ne k _ _ hk]

theorem mul1 {A B C : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A C) : stripMat A * stripMat B = stripMat C := by
  simpa using stripMat_mul_of_allStrips (Ws := [B]) (by simp [hB]) hA h

theorem one1 {A B : List Nat} (hA : wfMat A = true) (hB : wfMat B = true)
    (h : AllStrips [B] A idStrips) : stripMat A * stripMat B = 1 := by
  simpa using stripMat_mul_eq_one (Ws := [B]) (by simp [hB]) hA h

theorem regsPre_bMat : bMat (regS 37) = stripMat S0 ∧ bMat (regS 110) = stripMat v142 ∧
    bMat (regS 161) = stripMat v168 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regsPre_ok
  have h37 : ∀ i ∈ prog.drop 157, insOut i ≠ 37 := by decide +kernel
  have h110 : ∀ i ∈ prog.drop 157, insOut i ≠ 110 := by decide +kernel
  have h161 : ∀ i ∈ prog.drop 157, insOut i ≠ 161 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · unfold regS; rw [runG_prog_eq h37]; exact hR 0 (by norm_num)
  · unfold regS; rw [runG_prog_eq h110]; exact hR 1 (by norm_num)
  · unfold regS; rw [runG_prog_eq h161]; exact hR 2 (by norm_num)

/-- `s0 = reg 37` has order 3, and `gC = reg 110`, `gD = reg 161` commute with it. -/
theorem s0_facts : regS 37 ^ 3 = 1 ∧ regS 37 ≠ 1 ∧ regS 110 ≠ 1 ∧
    regS 110 * regS 37 = regS 37 * regS 110 ∧ regS 161 * regS 37 = regS 37 * regS 161 := by
  obtain ⟨v_S0, v_C, v_D⟩ := regsPre_bMat
  have e2 : stripMat S0S0 = stripMat S0 ^ 2 := by
    rw [← mul1 (C := S0S0) wf_S0 wf_S0 (by bm_strips4 CFSG.KC.BM.P3A.c_S0S0 69), sq]
  have ne1 : ∀ {A : List Nat} (hA : wfMat A = true)
      (h : notB (Nat.beq (A.getD 0 0) (idS 0)) = true), stripMat A ≠ 1 :=
    fun hA h => stripMat_ne_one_of_strip hA (by norm_num) h
  refine ⟨bMat_injective ?_, fun h => ne1 wf_S0 neS0 (v_S0 ▸ by rw [h]; exact map_one _), ?_, ?_, ?_⟩
  · rw [map_pow, map_one, v_S0, pow_succ, ← e2]
    exact one1 wf_S0S0 wf_S0 (by bm_strips4 CFSG.KC.BM.P3A.c_S0S0S0 69)
  · intro h
    exact ne1 wf_v142 nev142 (v_C ▸ by rw [h]; exact map_one _)
  · refine bMat_injective ?_
    rw [map_mul, map_mul, v_C, v_S0, mul1 (C := S0GC) wf_v142 wf_S0 (by bm_strips4 CFSG.KC.BM.P3A.c_C1S0 69),
      mul1 (C := S0GC) wf_S0 wf_v142 (by bm_strips4 CFSG.KC.BM.P3A.c_S0C1 69)]
  · refine bMat_injective ?_
    rw [map_mul, map_mul, v_D, v_S0, mul1 (C := S0GD) wf_v168 wf_S0 (by bm_strips4 CFSG.KC.BM.P3A.c_C2S0 69),
      mul1 (C := S0GD) wf_S0 wf_v168 (by bm_strips4 CFSG.KC.BM.P3A.c_S0C2 69)]

end CFSG.LeanEval.Ore.P3A
