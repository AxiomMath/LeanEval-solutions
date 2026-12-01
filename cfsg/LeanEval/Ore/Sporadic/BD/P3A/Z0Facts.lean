module

public import CFSG.Monster.B.Final.SeedUnit
public import Certificates.Kernel.BabyMonster.Seeds
public import CFSG.Certificates.Kernel.BabyMonster.StripNeSound
public import CFSG.Certificates.Kernel.BabyMonster.Chain4
public import CFSG.Certificates.Kernel.BabyMonster.Sound
public import LeanEval.Ore.Sporadic.B.Primes.Glue
public import LeanEval.Ore.Sporadic.B.P3A.GWords
public import LeanEval.Ore.Sporadic.B.P3A.Z0Reg
public import LeanEval.Ore.Sporadic.B.P3A.Z0D
public import LeanEval.Ore.Sporadic.B.P3A.Z0C
public import LeanEval.Ore.Sporadic.B.P3A.Z0W
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.BD.P3A.ZBFacts
public import LeanEval.Ore.Sporadic.BD.P3A.SideDefs

/-!
# P3A: the last tree element (`Z0Facts`)

`y = regS 1143` conjugates `treeQ(spec 18)^8 = Y_16b` to `regS 1125 = ZB`.  All registers are
certified from segments of the program (`B/P3A/Z0Reg.lean`), the tree element from the strip
certificates `B/P3A/Z0C.lean` (copies of `GT18*` with `GC := v142`, `GD := v168`).
-/

public section

namespace CFSG.LeanEval.Ore.P3AZ

open CFSG.KC.BM CFSG.KC.BM.P3A CFSG.KC.BM.P3Z CFSG.Monster.B CFSG.Monster.B.Pinned
  CFSG.Monster.B.Primes.Native CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.P3AG

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem cancel_A1 {X Y : Matrix (Fin 4370) (Fin 4370) (ZMod 2)}
    (h : X * stripMat CFSG.KC.BM.Seeds.A1 = Y * stripMat CFSG.KC.BM.Seeds.A1) : X = Y := by
  have hu : IsUnit (stripMat CFSG.KC.BM.Seeds.A1) := by
    rw [← CertificateChecks.KernelBM.genA₁_eq_stripMat, ← bMat_bA₁]
    exact (Group.isUnit bA₁).map bMat
  exact hu.mul_left_inj.1 h

theorem vC : bMat (regS 110) = stripMat CFSG.KC.BM.P3A.v142 := regsPre_bMat.2.1
theorem vD : bMat (regS 161) = stripMat CFSG.KC.BM.P3A.v168 := regsPre_bMat.2.2

theorem vCI : bMat (regS 110)⁻¹ = stripMat CI :=
  map_inv_eq_of_mul_eq_one bMat (regS 110) (by
    rw [vC]; exact one1 CFSG.KC.BM.P3A.wf_v142 wf_CI (by bm_strips4 CFSG.KC.BM.P3Z.c_CI 69))
theorem vDI : bMat (regS 161)⁻¹ = stripMat DI :=
  map_inv_eq_of_mul_eq_one bMat (regS 161) (by
    rw [vD]; exact one1 CFSG.KC.BM.P3A.wf_v168 wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_DI 69))

/-- The matrices of the four letters (the two generators `v142`, `v168` and their inverses `CI`,
`DI`) as strip matrices over `ZMod 2`, indexed by `(generator, inverse?)`. -/
noncomputable def LCD : ℕ × Bool → Matrix (Fin 4370) (Fin 4370) (ZMod 2) := fun l =>
  if l.2 then (if l.1 = 0 then stripMat CFSG.KC.BM.P3A.v142 else stripMat CFSG.KC.BM.P3A.v168)
  else (if l.1 = 0 then stripMat CI else stripMat DI)

theorem hLCD : ∀ l : ℕ × Bool,
    bMat (if l.2 then img2 (regS 110) (regS 161) l.1 else (img2 (regS 110) (regS 161) l.1)⁻¹) =
      LCD l := by
  rintro ⟨i, s⟩
  by_cases hi : i = 0 <;> cases s <;> simp [LCD, img2, hi, vC, vD, vCI, vDI]

theorem wp_u18 : bMat (wordProd (img2 (regS 110) (regS 161)) gTU18) = stripMat TU18_9 := by
  refine wordProd_chain bMat (img2 (regS 110) (regS 161)) LCD hLCD gTU18 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat DI | 2 => stripMat TU18_2 | 3 => stripMat TU18_3 | 4 => stripMat TU18_4 | 5 => stripMat TU18_5 | 6 => stripMat TU18_6 | 7 => stripMat TU18_7 | 8 => stripMat TU18_8 | 9 => stripMat TU18_9 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 9 := by
    have : (gTU18).length = 9 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 wf_DI wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_2 69)).symm
  · exact (mul1 wf_TU18_2 CFSG.KC.BM.P3A.wf_v142 (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_3 69)).symm
  · exact (mul1 wf_TU18_3 wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_4 69)).symm
  · exact (mul1 wf_TU18_4 wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_5 69)).symm
  · exact (mul1 wf_TU18_5 wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_6 69)).symm
  · exact (mul1 wf_TU18_6 wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_7 69)).symm
  · exact (mul1 wf_TU18_7 CFSG.KC.BM.P3A.wf_v142 (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_8 69)).symm
  · exact (mul1 wf_TU18_8 wf_DI (by bm_strips4 CFSG.KC.BM.P3Z.c_TU18_9 69)).symm

theorem wp_v18 : bMat (wordProd (img2 (regS 110) (regS 161)) gTV18) = stripMat TV18_12 := by
  refine wordProd_chain bMat (img2 (regS 110) (regS 161)) LCD hLCD gTV18 (fun j : ℕ => (match j with | 0 => (1 : Matrix (Fin 4370) (Fin 4370) (ZMod 2)) | 1 => stripMat CFSG.KC.BM.P3A.v168 | 2 => stripMat TV18_2 | 3 => stripMat TV18_3 | 4 => stripMat TV18_4 | 5 => stripMat TV18_5 | 6 => stripMat TV18_6 | 7 => stripMat TV18_7 | 8 => stripMat TV18_8 | 9 => stripMat TV18_9 | 10 => stripMat TV18_10 | 11 => stripMat TV18_11 | 12 => stripMat TV18_12 | _ => 1)) rfl ?_
  intro j hj
  have hj' : j < 12 := by
    have : (gTV18).length = 12 := rfl
    omega
  interval_cases j
  · exact (one_mul _).symm
  · exact (mul1 CFSG.KC.BM.P3A.wf_v168 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_2 69)).symm
  · exact (mul1 wf_TV18_2 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_3 69)).symm
  · exact (mul1 wf_TV18_3 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_4 69)).symm
  · exact (mul1 wf_TV18_4 CFSG.KC.BM.P3A.wf_v142 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_5 69)).symm
  · exact (mul1 wf_TV18_5 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_6 69)).symm
  · exact (mul1 wf_TV18_6 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_7 69)).symm
  · exact (mul1 wf_TV18_7 CFSG.KC.BM.P3A.wf_v142 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_8 69)).symm
  · exact (mul1 wf_TV18_8 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_9 69)).symm
  · exact (mul1 wf_TV18_9 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_10 69)).symm
  · exact (mul1 wf_TV18_10 CFSG.KC.BM.P3A.wf_v142 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_11 69)).symm
  · exact (mul1 wf_TV18_11 CFSG.KC.BM.P3A.wf_v168 (by bm_strips4 CFSG.KC.BM.P3Z.c_TV18_12 69)).symm

theorem pw_u18 : stripMat PU18_q2 = stripMat TU18_9 ^ 4 := by
  have p_TU18_9 : stripMat TU18_9 = stripMat TU18_9 ^ 1 := (pow_one _).symm
  have p_PU18_q1 : stripMat PU18_q1 = stripMat TU18_9 ^ 2 := by
    rw [← mul1 (C := PU18_q1) wf_TU18_9 wf_TU18_9 (by bm_strips4 CFSG.KC.BM.P3Z.c_PU18_q1 69), sq]
  have p_PU18_q2 : stripMat PU18_q2 = stripMat TU18_9 ^ 4 := by
    rw [← mul1 (C := PU18_q2) wf_PU18_q1 wf_PU18_q1 (by bm_strips4 CFSG.KC.BM.P3Z.c_PU18_q2 69), p_PU18_q1, ← pow_add]
  exact p_PU18_q2

theorem pw_v18 : stripMat PV18_a0 = stripMat TV18_12 ^ 3 := by
  have p_TV18_12 : stripMat TV18_12 = stripMat TV18_12 ^ 1 := (pow_one _).symm
  have p_PV18_q1 : stripMat PV18_q1 = stripMat TV18_12 ^ 2 := by
    rw [← mul1 (C := PV18_q1) wf_TV18_12 wf_TV18_12 (by bm_strips4 CFSG.KC.BM.P3Z.c_PV18_q1 69), sq]
  have p_PV18_a0 : stripMat PV18_a0 = stripMat TV18_12 ^ 3 := by
    rw [← mul1 (C := PV18_a0) wf_TV18_12 wf_PV18_q1 (by bm_strips4 CFSG.KC.BM.P3Z.c_PV18_a0 69), p_PV18_q1, ← pow_succ']
  exact p_PV18_a0

theorem tq_18 : bMat (treeQ (regS 110) (regS 161) (gTU18, 4, gTV18, 3)) = stripMat QG18 := by
  unfold treeQ
  simp only [map_mul, map_pow]
  rw [wp_u18, wp_v18, ← pw_u18, ← pw_v18]
  exact mul1 (C := QG18) wf_PU18_q2 wf_PV18_a0 (by bm_strips4 CFSG.KC.BM.P3Z.c_QG18 69) 

theorem tq_eq_18 : stripMat QG18 = stripMat CFSG.KC.BM.P3A.Q_16b :=
  cancel_A1 (by rw [mul1 (C := QGA18) wf_QG18 CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3Z.c_QGA18 69)]; exact (mul1 (C := QGA18) CFSG.KC.BM.P3A.wf_Q_16b CFSG.KC.BM.Seeds.wf_A1 (by bm_strips4 CFSG.KC.BM.P3Z.c_qA18 69)).symm)


theorem q16_pow : stripMat CFSG.KC.BM.P3A.Y_16b = stripMat CFSG.KC.BM.P3A.Q_16b ^ 8 := by
  have e2 : stripMat v1057 = stripMat CFSG.KC.BM.P3A.Q_16b ^ 2 := by
    rw [← (mul1 (C := v1057) CFSG.KC.BM.P3A.wf_Q_16b CFSG.KC.BM.P3A.wf_Q_16b
      (by bm_strips4 CFSG.KC.BM.P3A.c_v1057 69)), sq]
  have e4 : stripMat v1058 = stripMat CFSG.KC.BM.P3A.Q_16b ^ 4 := by
    rw [← (mul1 (C := v1058) CFSG.KC.BM.P3A.wf_v1057 CFSG.KC.BM.P3A.wf_v1057
      (by bm_strips4 CFSG.KC.BM.P3A.c_v1058 69)), e2, ← pow_add]
  rw [← (mul1 (C := CFSG.KC.BM.P3A.Y_16b) CFSG.KC.BM.P3A.wf_v1058 CFSG.KC.BM.P3A.wf_v1058
    (by bm_strips4 CFSG.KC.BM.P3A.c_Y_16b 69)), e4, ← pow_add]

theorem comm_16b : stripMat CFSG.KC.BM.P3A.C_16b * stripMat CFSG.KC.BM.P3A.Y_16b =
    stripMat CFSG.KC.BM.P3A.ZB * stripMat CFSG.KC.BM.P3A.C_16b := by
  rw [(mul1 (C := CY) CFSG.KC.BM.P3A.wf_C_16b CFSG.KC.BM.P3A.wf_Y_16b
    (by bm_strips4 CFSG.KC.BM.P3Z.c_CY 69)),
    (mul1 (C := CY) CFSG.KC.BM.P3A.wf_ZB CFSG.KC.BM.P3A.wf_C_16b
    (by bm_strips4 CFSG.KC.BM.P3Z.c_ZC 69))]

theorem treeSpec_18 : treeSpecs.getD (Fin.last 18 : Fin 19) dTree = (gTU18, 4, gTV18, 3) := by
  decide +kernel

/-- the split of `runG prog` at position `n`, for a register not written afterwards -/
theorem runG_split (n k : ℕ) (h : ∀ i ∈ prog.drop n, CFSG.LeanEval.Ore.P3A.insOut i ≠ k) :
    runG prog bA₁ bA₂ k = (prog.take n).foldl insStepG (progInit bA₁ bA₂) k := by
  conv_lhs => rw [← List.take_append_drop n prog]
  unfold runG
  rw [List.foldl_append, foldl_insStepG_of_ne k _ _ h]

theorem bMat_regS_1111 : bMat (regS 1111) = stripMat CFSG.KC.BM.P3A.Y_16b := by
  have hprog : prog = prog.take 968 ++ progQ ++ prog.drop 992 := by
    have h : (prog.drop 968).take 24 = progQ := by with_unfolding_all rfl
    rw [List.append_assoc, ← h]
    conv_lhs => rw [← List.take_append_drop 968 prog, ← List.take_append_drop 24 (prog.drop 968)]
    simp
  have h110 : ∀ i ∈ prog.drop 968, CFSG.LeanEval.Ore.P3A.insOut i ≠ 110 := by decide +kernel
  have h161 : ∀ i ∈ prog.drop 968, CFSG.LeanEval.Ore.P3A.insOut i ≠ 161 := by decide +kernel
  have h1111 : ∀ i ∈ prog.drop 992, CFSG.LeanEval.Ore.P3A.insOut i ≠ 1111 := by decide +kernel
  set ρ := (prog.take 968).foldl insStepG (progInit bA₁ bA₂) with hρ
  have e110 : ρ 110 = regS 110 := (runG_split 968 110 h110).symm
  have e161 : ρ 161 = regS 161 := (runG_split 968 161 h161).symm
  have hQ := regsQ_ok bMat ρ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simpa [e110] using vC
    · simpa [e161] using vD) (fun h => by simp at h) 1 (by norm_num)
  have : regS 1111 = progQ.foldl insStepG ρ 1111 := by
    unfold regS runG
    conv_lhs => rw [hprog]
    rw [List.foldl_append, List.foldl_append, foldl_insStepG_of_ne 1111 _ _ h1111]
  rw [this]
  simpa using hQ

theorem bMat_regS_1143 : bMat (regS 1143) = stripMat CFSG.KC.BM.P3A.C_16b := by
  have hprog : prog = prog.take 998 ++ progC := by
    have h : prog.drop 998 = progC := by with_unfolding_all rfl
    rw [← h]; exact (List.take_append_drop 998 prog).symm
  have h1 : ∀ i ∈ prog.take 998, CFSG.LeanEval.Ore.P3A.insOut i ≠ 1 := by decide +kernel
  have h2 : ∀ i ∈ prog.take 998, CFSG.LeanEval.Ore.P3A.insOut i ≠ 2 := by decide +kernel
  have h1111 : ∀ i ∈ prog.drop 998, CFSG.LeanEval.Ore.P3A.insOut i ≠ 1111 := by decide +kernel
  have h1125 : ∀ i ∈ prog.drop 998, CFSG.LeanEval.Ore.P3A.insOut i ≠ 1125 := by decide +kernel
  set ρ := (prog.take 998).foldl insStepG (progInit bA₁ bA₂) with hρ
  have e1 : ρ 1 = bA₁ := by
    rw [hρ, foldl_insStepG_of_ne 1 _ _ h1]; simp [progInit]
  have e2 : ρ 2 = bA₂ := by
    rw [hρ, foldl_insStepG_of_ne 2 _ _ h2]; simp [progInit]
  have e1111 : ρ 1111 = regS 1111 := (runG_split 998 1111 h1111).symm
  have e1125 : ρ 1125 = regS 1125 := (runG_split 998 1125 h1125).symm
  have hC := regsC_ok bMat ρ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [e1, bMat_bA₁] using CertificateChecks.KernelBM.genA₁_eq_stripMat
    · simpa [e2, bMat_bA₂] using CertificateChecks.KernelBM.genA₂_eq_stripMat
    · simpa [e1111] using bMat_regS_1111
    · simpa [e1125] using regS_1125_bMat) (fun h => by simp at h) 0 (by norm_num)
  have : regS 1143 = progC.foldl insStepG ρ 1143 := by
    unfold regS runG
    conv_lhs => rw [hprog]
    rw [List.foldl_append]
  rw [this]
  simpa using hC

end CFSG.LeanEval.Ore.P3AZ

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.P3AZ CFSG.Sporadic.Bridge.TwoGen
  CFSG.Sporadic.Bridge

/-- `treeQ(spec 18)^8` is conjugate to `regS 1125` (the matrix `ZB`), via `y = regS 1143`. -/
theorem z0Facts_proved : Z0Facts (regS 110) (regS 161) (regS 1125) := by
  refine ⟨regS 1143, ?_⟩
  rw [treeSpec_18, mul_inv_eq_iff_eq_mul]
  refine bMat_injective ?_
  rw [map_mul, map_mul, map_pow, tq_18, tq_eq_18, bMat_regS_1143, regS_1125_bMat, ← q16_pow]
  exact comm_16b

end CFSG.HardMathSupport.Dickson.I271
