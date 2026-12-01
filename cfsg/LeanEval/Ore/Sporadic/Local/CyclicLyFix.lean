module

public import LeanEval.Ore.Sporadic.Local.CyclicLyFixData
public import LeanEval.Ore.Sporadic.Local.CyclicRankCert
public import LeanEval.Ore.Sporadic.Local.CyclicFixCount
public import Certificates.Kernel.Misc.LyDihFacts
public import CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic.LyCheck
public import CFSG.Sporadic.Schreier.LyCover
public import Certificates.Certificate3085

/-!
# Ly: fixed-space dimensions of `t_p` on `F₅^111` (`p = 7, 11, 31, 37, 67`)

`dim_of_cert`: a row-reduction certificate (`P`, `P⁻¹` literals, pivot list) for `t - 1`, checked
with the packed Ly arithmetic (`LyBSF.mulE`), gives `dim Fix(t) = k`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Cyclic.LyFix

open CFSG.KC.Ord CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.FixCount
open CFSG.LeanEval.Ore.Cyclic.RankCert

local notation "U" X:max => unpackL 111 12 1332 X

@[expose] def dig (X i j : Nat) : Nat := Nat.land (Nat.shiftRight X (1332 * i + 12 * j)) (2 ^ 12 - 1)

/-- packed `R`: a `1` at `(piv[t], k + t)`. -/
@[expose] def rOf (k : Nat) (piv : List Nat) : Nat :=
  (piv.zipIdx).foldl (fun acc ci => acc + 2 ^ (1332 * ci.1 + 12 * (k + ci.2))) 0

@[expose] def rowsOK (k X Y : Nat) : Bool :=
  (List.range k).all fun i => (List.range 111).all fun j => dig X i j == dig Y i j

@[expose] def addOK (k X Y : Nat) : Bool :=
  (List.range 111).all fun i => (List.range 111).all fun j =>
    (dig X i j + (if i = j ∧ k ≤ i then 1 else 0)) % 5 == dig Y i j % 5

/-- the matrix representation as a monoid hom -/
@[expose] noncomputable def matHom : J →* Matrix (Fin 111) (Fin 111) (ZMod 5) :=
  (Units.coeHom _).comp J.subtype

theorem matHom_apply (g : J) : matHom g = mat g := rfl

theorem tM_apply (X : Nat) (i j : Fin 111) :
    toMat 5 111 (U X) i j = ((dig X i.val j.val : ℕ) : ZMod 5) := by
  rw [toMat_apply]
  unfold unpackL
  rw [CFSG.KS.SporSch.LyM.ofFn_get! _ i.isLt, CFSG.KS.SporSch.LyM.ofFn_get! _ j.isLt]
  rfl

theorem tM_mul {X Y : Nat} (hX : vld X = true) (hY : vld Y = true) :
    toMat 5 111 (U (mul X Y)) = toMat 5 111 (U X) * toMat 5 111 (U Y) := by
  rw [← mulE hX hY, toMat_mulM]

theorem tM_one : toMat 5 111 (U ONE) = 1 := by rw [← idE, toMat_idM]

theorem dim_of_cert (w : List Int) (P Pi k : Nat) (piv : List Nat) (hk : k ≤ 111)
    (cv : vld P = true ∧ vld Pi = true ∧ vld (rOf k piv) = true)
    (c1 : Nat.beq (mul P Pi) ONE = true) (c2 : Nat.beq (mul Pi P) ONE = true)
    (c3 : rowsOK k (mul P (wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w)) P = true)
    (c4 : addOK k (mul P (rOf k piv))
      (mul (mul P (wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w)) (rOf k piv)) = true) :
    Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam w)) = k := by
  obtain ⟨vP, vPi, vR⟩ := cv
  obtain ⟨hG, vG⟩ := CertificateChecks.KernelLyDih.wordE w
  set Gp := wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w
  have rep : RepM (lySeedWordM w) (evalWord seedFam w) := repM_evalWordM repM_seedM repM_seedMInv w
  have hmat : mat (evalWord seedFam w) = toMat 5 111 (U Gp) := by
    unfold RepM at rep
    rw [← rep, hG]
  set M := mat (evalWord seedFam w)
  have e3 : ∀ i : Fin 111, i.val < k → toMat 5 111 (U (mul P Gp)) i = toMat 5 111 (U P) i := by
    intro i hi
    funext j
    rw [tM_apply, tM_apply]
    unfold rowsOK at c3
    rw [List.all_eq_true] at c3
    have := List.all_eq_true.1 (c3 i.val (List.mem_range.2 hi)) j.val (List.mem_range.2 j.isLt)
    rw [beq_iff_eq.1 this]
  have e4 : toMat 5 111 (U (mul (mul P Gp) (rOf k piv))) =
      toMat 5 111 (U (mul P (rOf k piv))) + dK 111 k := by
    ext i j
    rw [Matrix.add_apply, tM_apply, tM_apply]
    unfold addOK at c4
    rw [List.all_eq_true] at c4
    have h := beq_iff_eq.1 (List.all_eq_true.1 (c4 i.val (List.mem_range.2 i.isLt)) j.val
      (List.mem_range.2 j.isLt))
    have h' := congrArg (fun n : ℕ => (n : ZMod 5)) h
    simp only [ZMod.natCast_mod, Nat.cast_add] at h'
    rw [← h']
    simp only [dK, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> simp
  change Module.finrank (ZMod 5) (LinearMap.eqLocus (Matrix.vecMulLinear M) LinearMap.id) = k
  refine finrank_fix_of_cert (P := toMat 5 111 (U P)) (Pi := toMat 5 111 (U Pi))
    (R := toMat 5 111 (U (rOf k piv))) hk ?_ ?_ ?_ ?_
  · rw [← tM_mul vP vPi, Nat.eq_of_beq_eq_true c1, tM_one]
  · rw [← tM_mul vPi vP, Nat.eq_of_beq_eq_true c2, tM_one]
  · intro i hi
    rw [Matrix.mul_sub, Matrix.mul_one, hmat, ← tM_mul vP vG]
    funext j
    rw [Matrix.sub_apply, e3 i hi, sub_self]
    rfl
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hmat, ← tM_mul vP vG,
      ← tM_mul (mulV vP vG) vR, ← tM_mul vP vR, e4]
    abel

theorem order_of_word (w : List Int) (p : Nat) [Fact p.Prime]
    (c1 : Nat.beq (powR 5 12 1332 111 8 L H CM RM ONE
      (wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w) p) ONE = true)
    (c2 : Nat.beq (wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w) ONE = false) :
    orderOf (evalWord seedFam w) = p := by
  obtain ⟨hG, vG⟩ := CertificateChecks.KernelLyDih.wordE w
  set Gp := wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w
  have rep : RepM (lySeedWordM w) (evalWord seedFam w) := repM_evalWordM repM_seedM repM_seedMInv w
  rw [hG] at rep
  refine orderOf_eq_prime ?_ ?_
  · apply mat_injective
    rw [mat_pow', ← rep, ← toMat_powM, (powM_eq consts (hv vG) p).1, Nat.eq_of_beq_eq_true c1,
      mat_one, tM_one]
  · intro h1
    apply toMat_ne_of_diffMod5 (X := U Gp) (Y := U ONE)
    · rw [diffMod5_eq consts (hv vG) (hv vOne), c2]; rfl
    · rw [rep, h1, mat_one, tM_one]

/-! ### The five elements -/

theorem dim7 : Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam word7)) = 15 :=
  dim_of_cert word7 P7 Pi7 15 piv7 (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order7 : orderOf (evalWord seedFam word7) = 7 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact order_of_word word7 7 (by decide +kernel) (by decide +kernel)

theorem dim11 : Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam word11)) = 11 :=
  dim_of_cert word11 P11 Pi11 11 piv11 (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order11 : orderOf (evalWord seedFam word11) = 11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact order_of_word word11 11 (by decide +kernel) (by decide +kernel)

theorem dim31 : Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam word31)) = 3 :=
  dim_of_cert word31 P31 Pi31 3 piv31 (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order31 : orderOf (evalWord seedFam word31) = 31 := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact order_of_word word31 31 (by decide +kernel) (by decide +kernel)

theorem dim37 : Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam word37)) = 3 :=
  dim_of_cert word37 P37 Pi37 3 piv37 (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order37 : orderOf (evalWord seedFam word37) = 37 := by
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  exact order_of_word word37 37 (by decide +kernel) (by decide +kernel)

theorem dim67 : Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam word67)) = 1 :=
  dim_of_cert word67 P67 Pi67 1 piv67 (by norm_num)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem order67 : orderOf (evalWord seedFam word67) = 67 := by
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  exact order_of_word word67 67 (by decide +kernel) (by decide +kernel)

end CFSG.LeanEval.Ore.Cyclic.LyFix
