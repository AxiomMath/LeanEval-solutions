module

public import LeanEval.Ore.Sporadic.Ly77.Abstract
public import LeanEval.Ore.Sporadic.Ly77.Data
public import LeanEval.Ore.Sporadic.Ly77.T11
public import LeanEval.Ore.Sporadic.Local.CyclicLy
public import CFSG.Sporadic.Ly.Primitive

/-!
# Ly: no element of order `77`

`ly_no77 : ∀ u w : J, orderOf u = 7 → orderOf w = 11 → u * w ≠ w * u`, from `no77_abs` with
`ρ = matHom` (`J ≤ GL(111, 5)`), `t = t11 = word11`, `z = word7`, and
* `dim Fix(word7) = 15` (`CyclicLyFix.dim7`);
* `dim ker Φa(t11) = 50`: `Aphi` is checked entrywise against `G⁵ + 2G⁴ - G³ + G² + G - 1`
  (`G` = packed `t11`, powers by `LyBSF.mulE`), and a row-reduction certificate (`Pphi`, `Piphi`,
  `pivPhi`) gives `dim ker Aphi = 50`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Ly77

open CFSG.KC.Ord CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.FixCount
open CFSG.LeanEval.Ore.Cyclic.RankCert CFSG.LeanEval.Ore.Cyclic.LyFix Matrix

local notation "U" X:max => unpackL 111 12 1332 X

local instance fact5' : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- packed `t11` -/
@[expose] noncomputable def G1 : Nat := wordR 5 12 1332 111 8 L H CM RM GS GSI ONE word11
@[expose] noncomputable def G2 : Nat := mul G1 G1
@[expose] noncomputable def G3 : Nat := mul G2 G1
@[expose] noncomputable def G4 : Nat := mul G3 G1
@[expose] noncomputable def G5 : Nat := mul G4 G1

@[expose] noncomputable def comboOK (A : Nat) : Bool :=
  (List.range 111).all fun i => (List.range 111).all fun j =>
    dig A i j % 5 == (dig G5 i j + 2 * dig G4 i j + 4 * dig G3 i j + dig G2 i j + dig G1 i j +
      (if i = j then 4 else 0)) % 5

@[expose] def zeroRowsOK (k X : Nat) : Bool :=
  (List.range k).all fun i => (List.range 111).all fun j => dig X i j % 5 == 0

@[expose] def diagOK (k X : Nat) : Bool :=
  (List.range 111).all fun i => (List.range 111).all fun j =>
    dig X i j % 5 == (if i = j ∧ k ≤ i then 1 else 0)

theorem vG1 : vld G1 = true := (CertificateChecks.KernelLyDih.wordE word11).2

theorem mat_t11 : mat t11 = toMat 5 111 (U G1) := by
  obtain ⟨hG, -⟩ := CertificateChecks.KernelLyDih.wordE word11
  have rep : RepM (lySeedWordM word11) (evalWord seedFam word11) :=
    repM_evalWordM repM_seedM repM_seedMInv word11
  unfold RepM at rep
  rw [t11, ← rep, hG]
  rfl

theorem tM_pow5 : toMat 5 111 (U G5) = toMat 5 111 (U G1) ^ 5 ∧
    toMat 5 111 (U G4) = toMat 5 111 (U G1) ^ 4 ∧ toMat 5 111 (U G3) = toMat 5 111 (U G1) ^ 3 ∧
    toMat 5 111 (U G2) = toMat 5 111 (U G1) ^ 2 := by
  have v2 : vld G2 = true := mulV vG1 vG1
  have v3 : vld G3 = true := mulV v2 vG1
  have v4 : vld G4 = true := mulV v3 vG1
  have e2 : toMat 5 111 (U G2) = toMat 5 111 (U G1) ^ 2 := by
    rw [G2, tM_mul vG1 vG1, sq]
  have e3 : toMat 5 111 (U G3) = toMat 5 111 (U G1) ^ 3 := by
    rw [G3, tM_mul v2 vG1, e2, ← pow_succ]
  have e4 : toMat 5 111 (U G4) = toMat 5 111 (U G1) ^ 4 := by
    rw [G4, tM_mul v3 vG1, e3, ← pow_succ]
  have e5 : toMat 5 111 (U G5) = toMat 5 111 (U G1) ^ 5 := by
    rw [G5, tM_mul v4 vG1, e4, ← pow_succ]
  exact ⟨e5, e4, e3, e2⟩

theorem phiA_eq (hc : comboOK Aphi = true) : phiA (matHom t11) = toMat 5 111 (U Aphi) := by
  obtain ⟨e5, e4, e3, e2⟩ := tM_pow5
  rw [matHom_apply, mat_t11, phiA, ← e5, ← e4, ← e3, ← e2]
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

theorem dimPhi : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (phiA (matHom t11)))) = 50 := by
  rw [phiA_eq (by decide +kernel)]
  exact finrank_ker_of_cert Pphi Piphi 50 pivPhi (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem card_J_ly : Nat.card J = CFSG.LeanEval.Ore.Cyclic.nLy := CFSG.Sporadic.Ly.card_J

/-- **No element of order 7 commutes with an element of order 11 in Ly.** -/
theorem ly_no77 : ∀ u w : J, orderOf u = 7 → orderOf w = 11 → u * w ≠ w * u := by
  haveI : Finite J := Nat.finite_of_card_ne_zero (by rw [card_J_ly]; norm_num)
  exact no77_abs matHom order_t11 order7 (by rw [card_J_ly]; decide +kernel)
    (by rw [card_J_ly]; decide +kernel) dim7 dimPhi

/-- Corollary: Ly has no element of order `77`. -/
theorem ly_no_order77 : ¬ ∃ g : J, orderOf g = 77 := by
  rintro ⟨g, hg⟩
  have h7 : orderOf (g ^ 11) = 7 := by
    rw [orderOf_pow' g (by norm_num), hg]; norm_num
  have h11 : orderOf (g ^ 7) = 11 := by
    rw [orderOf_pow' g (by norm_num), hg]; norm_num
  exact ly_no77 _ _ h7 h11 (by rw [← pow_add, ← pow_add, add_comm])

end CFSG.LeanEval.Ore.Ly77
