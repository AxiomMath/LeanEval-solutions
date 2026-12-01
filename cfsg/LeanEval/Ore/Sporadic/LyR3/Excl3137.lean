module

public import LeanEval.Ore.Sporadic.LyR3.Excl3137Data
public import LeanEval.Ore.Sporadic.Local.CyclicLyFix
public import LeanEval.Ore.Sporadic.PrimeGraph
public import LeanEval.Ore.Sporadic.Local.CyclicLyModel
public import Mathlib.Tactic.IntervalCases

/-!
# Ly: no element of order 31 commutes with one of order 37

Same fixed-space argument as `Ly77`, over `F₅`, with `M = ρ t31`, `U = ρ z` (`z` of order 37) and `A = f(M)`,
`f = x³ + x - 1`, one of the ten cubic factors of `Φ₃₁` over `F₅`.  `W = ker f(t31)` has dimension `9` (kernel-checked
row-reduction certificate), `R = W (z - 1)` has `dim R ∈ [9 - 3, 9] = [6, 9]` (`dim Fix(z) = 3`), and `⟨z⟩` acts freely on
`R ∖ 0`, so `36 ∣ dim R`: impossible.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Excl3137

open CFSG.KC.Ord CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.FixCount
open CFSG.LeanEval.Ore.Cyclic.RankCert CFSG.LeanEval.Ore.Cyclic.LyFix Matrix


local notation "U" X:max => unpackL 111 12 1332 X

local instance fact5'' : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `f(M) = M³ + M - 1` -/
@[expose] def fpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 5)) : Matrix (Fin n) (Fin n) (ZMod 5) :=
  M ^ 3 + M + (4 : ZMod 5) • (1 : Matrix (Fin n) (Fin n) (ZMod 5))

theorem fpoly_comm {n : ℕ} {M X : Matrix (Fin n) (Fin n) (ZMod 5)} (h : M * X = X * M) :
    fpoly M * X = X * fpoly M := by
  have hc : Commute M X := h
  exact (((hc.pow_left 3).add_left hc).add_left ((Commute.one_left X).smul_left (4 : ZMod 5))).eq

theorem fpoly_fix {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 5)} {v : Fin n → ZMod 5}
    (h : v ᵥ* M = v) : v ᵥ* fpoly M = v := by
  have hp := vecMul_pow_of_fix h
  simp only [fpoly, vecMul_add, vecMul_smul, hp, vecMul_one, h]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
  reduce_mod_char

theorem arith {r : ℕ} (h6 : 6 ≤ r) (h9 : r ≤ 9) (c37 : 5 ^ r ≡ 1 [MOD 37]) : False := by
  unfold Nat.ModEq at c37
  interval_cases r <;> revert c37 <;> decide

/-- the group-level statement: `ρ : G → GL_n(F₅)`, `31 ∥ |G|`, `37 ∥ |G|`, `dim Fix(z) = 3` for a `z` of order 37 and
`dim ker f(t) = 9` for a `t` of order 31.  Then no element of order 37 commutes with one of order 31. -/
theorem excl_abs {G : Type*} [Group G] [Finite G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) (ZMod 5)) {t z : G}
    (ht : orderOf t = 31) (hz : orderOf z = 37) (h31 : ¬ 31 ^ 2 ∣ Nat.card G)
    (h37 : ¬ 37 ^ 2 ∣ Nat.card G) (hdz : Module.finrank (ZMod 5) (fixS ρ z) = 3)
    (hW : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (fpoly (ρ t)))) = 9) :
    ∀ u w : G, orderOf u = 37 → orderOf w = 31 → u * w ≠ w * u := by
  intro u w hu hw hc
  have hp31 : Nat.Prime 31 := by norm_num
  have hp37 : Nat.Prime 37 := by norm_num
  obtain ⟨x, k, hk0, hk31, hx⟩ :=
    CFSG.LeanEval.Ore.exists_conj_eq_pow hp31 (ht ▸ orderOf_dvd_natCard t) h31 ht hw
  set u' := x * u * x⁻¹ with hu'
  have hc' : u' * t ^ k = t ^ k * u' := by
    rw [← hx, hu']
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc u w, hc, mul_assoc]
  have hcop : Nat.Coprime k (orderOf t) := by
    rw [ht, Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp31).2 (fun hd => by
      have := Nat.le_of_dvd hk0 hd; omega)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have hct : u' * t = t * u' := by
    have := ((show Commute u' (t ^ k) from hc').pow_right m).eq
    rwa [hm] at this
  have hou' : orderOf u' = 37 := by
    have := orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective u
    rw [← hu]; exact this
  haveI : Fact (Nat.Prime 31) := ⟨hp31⟩
  haveI : Fact (Nat.Prime 37) := ⟨hp37⟩
  have hU : ρ u' ^ 37 = 1 := by rw [← map_pow, ← hou', pow_orderOf_eq_one, map_one]
  have hM : ρ t ^ 31 = 1 := by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hUM : ρ u' * ρ t = ρ t * ρ u' := by rw [← map_mul, ← map_mul, hct]
  have hker : LinearMap.ker (vecMulLinear (ρ u' - 1)) = fixS ρ u' := by
    ext v
    rw [LinearMap.mem_ker, vecMulLinear_apply, mem_fixS, vecMul_sub, vecMul_one, sub_eq_zero]
  have hF : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (ρ u' - 1))) ≤ 3 := by
    rw [hker, finrank_fixS_of_order ρ hp37 h37 hz hou', hdz]
  refine CFSG.LeanEval.Ore.PrimeGraph.no_comm_mat (r := 37) (s := 31) (A := fpoly (ρ t)) hU hM
    (by decide) hUM (fpoly_comm hUM.symm) (fpoly_comm rfl) ?_ hW hF ?_
  · intro v hv hfix
    have h1 := fpoly_fix hfix
    rwa [hv, eq_comm] at h1
  · intro r h1 h2 hh
    have c37 := hh.1
    rw [ZMod.card] at c37
    exact arith (by omega) h2 c37

/-! ### The kernel-checked dimension `dim ker f(t31) = 9` -/

@[expose] noncomputable def H1 : Nat := wordR 5 12 1332 111 8 L H CM RM GS GSI ONE word31
@[expose] noncomputable def H2 : Nat := mul H1 H1
@[expose] noncomputable def H3 : Nat := mul H2 H1

@[expose] noncomputable def comboOK (A : Nat) : Bool :=
  (List.range 111).all fun i => (List.range 111).all fun j =>
    dig A i j % 5 == (dig H3 i j + dig H1 i j + (if i = j then 4 else 0)) % 5

@[expose] def zeroRowsOK (k X : Nat) : Bool :=
  (List.range k).all fun i => (List.range 111).all fun j => dig X i j % 5 == 0

@[expose] def diagOK (k X : Nat) : Bool :=
  (List.range 111).all fun i => (List.range 111).all fun j =>
    dig X i j % 5 == (if i = j ∧ k ≤ i then 1 else 0)

theorem vH1 : vld H1 = true := (CertificateChecks.KernelLyDih.wordE word31).2

theorem mat_t31 : mat (evalWord seedFam word31) = toMat 5 111 (U H1) := by
  obtain ⟨hG, -⟩ := CertificateChecks.KernelLyDih.wordE word31
  have rep : RepM (lySeedWordM word31) (evalWord seedFam word31) :=
    repM_evalWordM repM_seedM repM_seedMInv word31
  unfold RepM at rep
  rw [← rep, hG]
  rfl

theorem fpoly_eq (hc : comboOK Af = true) :
    fpoly (matHom (evalWord seedFam word31)) = toMat 5 111 (U Af) := by
  have v2 : vld H2 = true := mulV vH1 vH1
  have v3 : vld H3 = true := mulV v2 vH1
  have e2 : toMat 5 111 (U H2) = toMat 5 111 (U H1) ^ 2 := by
    rw [H2, tM_mul vH1 vH1, sq]
  have e3 : toMat 5 111 (U H3) = toMat 5 111 (U H1) ^ 3 := by
    rw [H3, tM_mul v2 vH1, e2, ← pow_succ]
  rw [matHom_apply, mat_t31, fpoly, ← e3]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, tM_apply]
  unfold comboOK at hc
  have h := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hc i.val (List.mem_range.2 i.isLt))
    j.val (List.mem_range.2 j.isLt))
  have h' := congrArg (fun n : ℕ => (n : ZMod 5)) h
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
  rw [h']
  by_cases hij : i = j
  · subst hij; simp
  · have : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp [hij, this]

theorem finrank_ker_of_cert {A : Nat} (P Pi k : Nat) (piv : List Nat) (hk : k ≤ 111)
    (cv : vld A = true ∧ vld P = true ∧ vld Pi = true ∧ vld (rOf k piv) = true)
    (c1 : Nat.beq (mul P Pi) ONE = true) (c2 : Nat.beq (mul Pi P) ONE = true)
    (c3 : zeroRowsOK k (mul P A) = true) (c4 : diagOK k (mul (mul P A) (rOf k piv)) = true) :
    Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (toMat 5 111 (U A)))) = k := by
  obtain ⟨vA, vP, vPi, vR⟩ := cv
  have e : LinearMap.ker (vecMulLinear (toMat 5 111 (U A))) =
      LinearMap.eqLocus (vecMulLinear (toMat 5 111 (U A) + 1)) LinearMap.id := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_eqLocus, vecMulLinear_apply, vecMulLinear_apply,
      LinearMap.id_apply, vecMul_add, vecMul_one, add_eq_right]
  rw [e]
  refine finrank_fix_of_cert (P := toMat 5 111 (U P)) (Pi := toMat 5 111 (U Pi))
    (R := toMat 5 111 (U (rOf k piv))) hk ?_ ?_ ?_ ?_
  · rw [← tM_mul vP vPi, Nat.eq_of_beq_eq_true c1, tM_one]
  · rw [← tM_mul vPi vP, Nat.eq_of_beq_eq_true c2, tM_one]
  · intro i hi
    rw [add_sub_cancel_right, ← tM_mul vP vA]
    funext j
    rw [tM_apply]
    unfold zeroRowsOK at c3
    have h := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 c3 i.val (List.mem_range.2 hi))
      j.val (List.mem_range.2 j.isLt))
    rw [_root_.Pi.zero_apply, ← ZMod.natCast_mod, h, Nat.cast_zero]
  · rw [add_sub_cancel_right, ← tM_mul vP vA, ← tM_mul (mulV vP vA) vR]
    ext i j
    rw [tM_apply]
    unfold diagOK at c4
    have h := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 c4 i.val (List.mem_range.2 i.isLt))
      j.val (List.mem_range.2 j.isLt))
    rw [← ZMod.natCast_mod, h]
    simp only [dK, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> simp

theorem dim_f31 : Module.finrank (ZMod 5)
    (LinearMap.ker (vecMulLinear (fpoly (matHom (evalWord seedFam word31))))) = 9 := by
  rw [fpoly_eq (by decide +kernel)]
  exact finrank_ker_of_cert Pf Pif 9 pivF (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **No element of order 37 commutes with an element of order 31 in Ly.** -/
theorem ly_no_31_37 : ∀ u w : J, orderOf u = 37 → orderOf w = 31 → u * w ≠ w * u := by
  haveI : Finite J := Nat.finite_of_card_ne_zero (by rw [CFSG.LeanEval.Ore.Cyclic.LyModel.hG]; norm_num)
  exact excl_abs matHom order31 order37 (by rw [CFSG.LeanEval.Ore.Cyclic.LyModel.hG]; decide +kernel)
    (by rw [CFSG.LeanEval.Ore.Cyclic.LyModel.hG]; decide +kernel) dim37 dim_f31

end CFSG.LeanEval.Ore.LyR3.Excl3137
