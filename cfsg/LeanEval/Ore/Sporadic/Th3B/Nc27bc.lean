module

public import LeanEval.Ore.Sporadic.Th3B.Cls72
public import LeanEval.Ore.Sporadic.Th3B.Reps

/-!
# Th, 3B: `27b` is not conjugate to its inverse (`nc_27b_27c` with `27c := (27b)⁻¹`)

A `u` with `u g u⁻¹ = g⁻¹` inverts `zJ = g⁹`, so does `x1`; hence `c := x1 u` centralises `zJ`, i.e. lies in
`⟨c1,c2⟩` (`cent_zJ_eq`), and `c g c⁻¹ = x1 g⁻¹ x1 = h`.  The block permutations of `g` and `h` on the 81
blocks of `X` differ by no conjugation by a block permutation of `⟨c1,c2⟩` (`Good`): `PHL ∉ CLT`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.Th3B

open CertificateChecks.KernelThCent CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.ThCent
  CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.SectionRank.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp CFSG.KD

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem ev_eq_of_evN {w w' : List ℕ} (h : evN w = evN w') : Act.ev LX w = Act.ev LX w' :=
  M_inj (by rw [mat_ev, mat_ev, h])

theorem ev_eq_one_of_evN {w : List ℕ} (h : evN w = ThS.ONE) : Act.ev LX w = 1 :=
  M_inj (by rw [mat_ev, h, mat_one, pkMat_one hkC])

@[expose] def ZW : List ℕ := (List.replicate 9 [0, 1]).flatten

theorem ev_ZW : Act.ev LX ZW = ThCent.zJ := by
  have h : Nat.beq (evN ZW) ZN = true := by decide +kernel
  exact M_inj (by rw [mat_ev, mat_zJ', Nat.eq_of_beq_eq_true h])

theorem x1_sq : ThCent.x1J * ThCent.x1J = 1 := by
  have h : Nat.beq (evN [0, 0]) ThS.ONE = true := by decide +kernel
  have := ev_eq_one_of_evN (Nat.eq_of_beq_eq_true h)
  simpa [Act.ev, LX] using this

theorem x1_z : ThCent.x1J * ThCent.zJ * ThCent.x1J = ThCent.zJ * ThCent.zJ := by
  have h : Nat.beq (evN ([0] ++ ZW ++ [0])) (evN (ZW ++ ZW)) = true := by decide +kernel
  have := ev_eq_of_evN (Nat.eq_of_beq_eq_true h)
  rw [Act.ev_append, Act.ev_append, Act.ev_append, ev_ZW] at this
  simpa [Act.ev, LX] using this

theorem mat_inv_mul (a : J) : 𝕄 a * 𝕄 a⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
theorem mat_inv_mul' (a : J) : 𝕄 a⁻¹ * 𝕄 a = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]

/-- the matrix of `h = x1 g⁻¹ x1`, from one kernel product `g x1 h x1 = 1` -/
theorem hmat : 𝕄 (ThCent.x1J * rep27b⁻¹ * ThCent.x1J) = pkMat ZH := by
  have h : Nat.beq (mulB ThS.c ThS.rm (mulB ThS.c ThS.rm (mulB ThS.c ThS.rm (evN word27b) X1N) ZH) X1N)
      ThS.ONE = true := by decide +kernel
  have hm := congrArg pkMat (Nat.eq_of_beq_eq_true h)
  rw [pkMat_mulB hkC, pkMat_mulB hkC, pkMat_mulB hkC, pkMat_one hkC, ← mat_rep27b, ← mat_x1x2.1] at hm
  have hX : 𝕄 ThCent.x1J * 𝕄 ThCent.x1J = 1 := by rw [← mat_mul, x1_sq, mat_one]
  have e1 : 𝕄 ThCent.x1J * pkMat ZH * 𝕄 ThCent.x1J = 𝕄 rep27b⁻¹ := by
    calc 𝕄 ThCent.x1J * pkMat ZH * 𝕄 ThCent.x1J
        = (𝕄 rep27b⁻¹ * 𝕄 rep27b) * (𝕄 ThCent.x1J * pkMat ZH * 𝕄 ThCent.x1J) := by
          rw [mat_inv_mul', Matrix.one_mul]
      _ = 𝕄 rep27b⁻¹ * (𝕄 rep27b * 𝕄 ThCent.x1J * pkMat ZH * 𝕄 ThCent.x1J) := by
          simp only [Matrix.mul_assoc]
      _ = 𝕄 rep27b⁻¹ := by rw [hm, Matrix.mul_one]
  rw [mat_mul, mat_mul]
  calc 𝕄 ThCent.x1J * 𝕄 rep27b⁻¹ * 𝕄 ThCent.x1J
      = 𝕄 ThCent.x1J * (𝕄 ThCent.x1J * pkMat ZH * 𝕄 ThCent.x1J) * 𝕄 ThCent.x1J := by rw [e1]
    _ = (𝕄 ThCent.x1J * 𝕄 ThCent.x1J) * pkMat ZH * (𝕄 ThCent.x1J * 𝕄 ThCent.x1J) := by
        simp only [Matrix.mul_assoc]
    _ = pkMat ZH := by rw [hX, Matrix.one_mul, Matrix.mul_one]

theorem hTG : chkAct VL (evN word27b) GTAB = true := by decide +kernel
theorem hTH : chkAct VL ZH HTAB = true := by decide +kernel

theorem pg_tab : ((List.range 729).all fun p => Nat.beq (bt (look GTAB p)) (PGL.getD (bt p) 0)) = true := by
  decide +kernel
theorem ph_tab : ((List.range 729).all fun p => Nat.beq (bt (look HTAB p)) (PHL.getD (bt p) 0)) = true := by
  decide +kernel

theorem nc_27b_inv : ¬ IsConj rep27b rep27b⁻¹ := by
  rintro ⟨u, hu⟩
  have hu' : (u : J) * rep27b = rep27b⁻¹ * u := hu.eq
  set g := rep27b with hg
  have hrg := rel_of_chk VL VOK_VL g (evN word27b) GTAB (mat_ev word27b) hTG
  have hrh := rel_of_chk VL VOK_VL (ThCent.x1J * g⁻¹ * ThCent.x1J) ZH HTAB hmat hTH
  -- `u` inverts `zJ = g^9`
  have hgz : g ^ 9 = ThCent.zJ := by
    have h : Nat.beq (powB ThS.c ThS.rm ThS.ONE (evN word27b) 9 6) ZN = true := by decide +kernel
    exact pow_eq_zJ word27b 9 (by norm_num) h
  have hug : (u : J) * g * (u : J)⁻¹ = g⁻¹ := by
    calc (u : J) * g * (u : J)⁻¹ = g⁻¹ * u * (u : J)⁻¹ := by rw [hu']
      _ = g⁻¹ := by group
  have huz : (u : J) * ThCent.zJ * (u : J)⁻¹ = ThCent.zJ⁻¹ := by
    rw [← hgz, ← inv_pow, ← hug, conj_pow]
  set x := ThCent.x1J with hx
  have hxx : x * x = 1 := x1_sq
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
  have hz3 : ThCent.zJ * ThCent.zJ * ThCent.zJ = 1 := by
    have := zJ_cube
    rwa [pow_succ, pow_two] at this
  have hzi : ThCent.zJ⁻¹ = ThCent.zJ * ThCent.zJ := by
    refine inv_eq_of_mul_eq_one_right ?_
    simpa [mul_assoc] using hz3
  -- `c := x u` centralises `zJ`
  set c : J := x * u with hc
  have hcz : c * ThCent.zJ * c⁻¹ = ThCent.zJ := by
    have h1 : c * ThCent.zJ * c⁻¹ = x * ((u : J) * ThCent.zJ * (u : J)⁻¹) * x⁻¹ := by
      rw [hc]; group
    have hxz : x * ThCent.zJ * x⁻¹ = ThCent.zJ⁻¹ := by rw [hxi, x1_z, hzi]
    rw [h1, huz]
    calc x * ThCent.zJ⁻¹ * x⁻¹ = (x * ThCent.zJ * x⁻¹)⁻¹ := by group
      _ = ThCent.zJ := by rw [hxz, inv_inv]
  have hcH : c ∈ Hc := by
    rw [← cent_zJ_eq, Subgroup.mem_centralizer_singleton_iff]
    exact mul_inv_eq_iff_eq_mul.1 hcz
  have hch : c * g * c⁻¹ = x * g⁻¹ * x := by
    have : c * g * c⁻¹ = x * ((u : J) * g * (u : J)⁻¹) * x⁻¹ := by rw [hc]; group
    rw [this, hug, hxi]
  obtain ⟨σ, σ', hσ, ht, hs, hb, hc1, hc2⟩ := good_Hc hcH
  -- the block permutations of `g` and `h` are related by `σ`
  have key : ∀ p < 729, PHL.getD (bt p) 0 = σ' (PGL.getD (σ (bt p)) 0) := by
    intro p hp
    have hpd : JA.dom p := by show p < VL.length; rw [len_VL]; exact hp
    obtain ⟨q, hq⟩ := ht p hpd
    have hqd : JA.dom q := JA.dom_r hq
    have hq729 : q < 729 := by have := hqd; simpa [JA, JAct, len_VL] using this
    have hg1 := hrg q hqd
    have hq'd : JA.dom (look GTAB q) := JA.dom_r hg1
    obtain ⟨r0, hr0⟩ := hs _ hq'd
    have hrel : JA.rel (c * g * c⁻¹) p r0 := JA.mul (JA.mul hq hg1) (JA.inv hr0)
    rw [hch] at hrel
    have hr0eq : r0 = look HTAB p := JA.func hrel (hrh p hpd)
    have b1 := hb p q hq
    have b2 : bt (look GTAB q) = PGL.getD (bt q) 0 := by
      have h1 := List.all_eq_true.1 pg_tab q (List.mem_range.2 hq729)
      exact Nat.eq_of_beq_eq_true h1
    have b3 := hb r0 _ hr0
    have hr0lt : r0 < 729 := by have := JA.dom_l hr0; simpa [JA, JAct, len_VL] using this
    obtain ⟨-, -, e1, -⟩ := hσ (bt r0) (bt_lt' hr0lt)
    have b4 : bt r0 = σ' (bt (look GTAB q)) := by rw [b3, e1]
    have b5 : bt (look HTAB p) = PHL.getD (bt p) 0 := by
      have h1 := List.all_eq_true.1 ph_tab p (List.mem_range.2 hp)
      exact Nat.eq_of_beq_eq_true h1
    rw [← b5, ← hr0eq, b4, b2, b1]
  have hPG : PGL ∈ CLT := List.contains_iff_mem.1 pg_in
  obtain ⟨π', hπ', e⟩ := hc1 PGL hPG
  have hPH : PHL = π' := by
    have hl1 : PHL.length = 81 := ph_len
    have hl2 : π'.length = 81 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 cls_len π' hπ')
    refine List.ext_getElem (by rw [hl1, hl2]) fun b hb1 hb2 => ?_
    have hb81 : b < 81 := by omega
    obtain ⟨p, hp, hbp⟩ := bt_surj' hb81
    have := key p hp
    rw [hbp] at this
    rw [← List.getD_eq_getElem _ 0 hb1, ← List.getD_eq_getElem _ 0 hb2, this, e b hb81]
  have hmem : PHL ∈ CLT := hPH ▸ hπ'
  have := ph_out
  rw [Bool.eq_false_iff] at this
  exact this (List.contains_iff_mem.2 hmem)

end CFSG.LeanEval.Ore.Th3B
