module

public import LeanEval.Ore.Sporadic.Th3B.Act
public import LeanEval.Ore.Sporadic.Th3B.Base

/-!
# Th, 3B: words in `x1J, x2J`, their packed matrices, and the action of `J` on the 729 vectors `X`
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Th3B

open CertificateChecks.KernelThCent CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.ThCent
  CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.SectionRank.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp CFSG.KD

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem hkC : BigS.constsOK ThS.c ThS.rm thcFwdData.ThS_tm0 thcFwdData.ThS_tm1 thcFwdData.ThS_tm2
      thcFwdData.ThS_tm3 thcFwdData.ThS_tm4 thcFwdData.ThS_tm5 thcFwdData.ThS_tm6
      thcFwdData.ThS_tm7 thcFwdData.ThS_up thcFwdData.ThS_dg ThS.ONE = true := fwd_mats.2.2.2

theorem M_inj {a b : J} (h : 𝕄 a = 𝕄 b) : a = b := Subtype.ext (Units.ext h)

/-- letters: `0 ↦ x1`, otherwise `x2` -/
@[expose] noncomputable def LX (l : ℕ) : J := if l = 0 then ThCent.x1J else ThCent.x2J

@[expose] noncomputable def LN (l : ℕ) : ℕ := if l = 0 then X1N else X2N

/-- force the argument to a literal before continuing (keeps the kernel from re-evaluating shared terms) -/
@[expose] def strictW (y : Nat) (k : Nat → Nat) : Nat := Nat.casesOn y (k 0) (fun n => k (n + 1))

theorem strictW_eq (y : Nat) (k : Nat → Nat) : strictW y k = k y := by cases y <;> rfl

@[expose] noncomputable def evNa : List ℕ → ℕ → ℕ
  | [], acc => acc
  | l :: w, acc => strictW (mulB ThS.c ThS.rm acc (LN l)) (fun m => evNa w m)

@[expose] noncomputable def evN (w : List ℕ) : ℕ := evNa w ThS.ONE

/-- `acc * M^e`, computed with forced intermediate values -/
@[expose] noncomputable def powS (M : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => strictW (mulB ThS.c ThS.rm acc M) (fun m => powS M k m)

theorem pkMat_powS (M : ℕ) : ∀ (e acc : ℕ), pkMat (powS M e acc) = pkMat acc * pkMat M ^ e
  | 0, acc => by simp [powS]
  | k + 1, acc => by
    rw [powS, strictW_eq, pkMat_powS M k, pkMat_mulB hkC, pow_succ', Matrix.mul_assoc]

theorem mat_LX (l : ℕ) : 𝕄 (LX l) = pkMat (LN l) := by
  unfold LX LN
  by_cases h : l = 0
  · simp only [h, if_true]; exact mat_x1x2.1
  · simp only [h, if_false]; exact mat_x1x2.2

theorem mat_ev_aux : ∀ (w : List ℕ) (acc : ℕ) (g : J), 𝕄 g = pkMat acc →
    𝕄 (g * Act.ev LX w) = pkMat (evNa w acc)
  | [], acc, g, h => by simp [Act.ev, evNa, h]
  | l :: w, acc, g, h => by
    rw [evNa, strictW_eq, Act.ev_cons, ← mul_assoc]
    exact mat_ev_aux w _ _ (by rw [mat_mul, h, mat_LX, pkMat_mulB hkC])

theorem mat_ev (w : List ℕ) : 𝕄 (Act.ev LX w) = pkMat (evN w) := by
  have := mat_ev_aux w ThS.ONE 1 (by rw [mat_one, pkMat_one hkC])
  rwa [one_mul] at this

@[expose] noncomputable def ZN : ℕ := powB ThS.c ThS.rm ThS.ONE (mulB ThS.c ThS.rm X1N X2N) 9 4

theorem mat_zJ' : 𝕄 ThCent.zJ = pkMat ZN := by
  unfold ThCent.zJ ZN
  rw [mat_pow, mat_mul, pkMat_powB hkC _ _ _ (by norm_num), pkMat_mulB hkC, mat_x1x2.1, mat_x1x2.2]

/-! ### the action on vectors -/

theorem pkVec_inj {v w : ℕ} (hv : v < 2 ^ 248) (hw : w < 2 ^ 248) (h : pkVec v = pkVec w) : v = w := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 248
  · have := congrFun h ⟨b, hb⟩
    simp only [pkVec_apply] at this
    cases h1 : v.testBit b <;> cases h2 : w.testBit b <;> simp_all
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))]

@[expose] def vecAt (V : List ℕ) (p : ℕ) : ℕ := V.getD p 0

@[expose] def VOK (V : List ℕ) : Prop := V.Nodup ∧ ∀ v ∈ V, v < 2 ^ 248

theorem vecAt_mem {V : List ℕ} {p : ℕ} (h : p < V.length) : vecAt V p ∈ V := by
  unfold vecAt
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

@[expose] noncomputable def JAct (V : List ℕ) (hV : VOK V) : Act J where
  dom p := p < V.length
  rel M p q := p < V.length ∧ q < V.length ∧
    Matrix.vecMul (pkVec (vecAt V p)) (𝕄 M) = pkVec (vecAt V q)
  dom_l := fun h => h.1
  dom_r := fun h => h.2.1
  one := fun {p} hp => ⟨hp, hp, by rw [mat_one, Matrix.vecMul_one]⟩
  mul := fun {a b p q r} ha hb => ⟨ha.1, hb.2.1, by
    rw [mat_mul, ← Matrix.vecMul_vecMul, ha.2.2, hb.2.2]⟩
  inv := fun {a p q} ha => ⟨ha.2.1, ha.1, by
    rw [← ha.2.2, Matrix.vecMul_vecMul, mat_mul_inv, Matrix.vecMul_one]⟩
  func := fun {a p q q'} h1 h2 => by
    have e := pkVec_inj (hV.2 _ (vecAt_mem h1.2.1)) (hV.2 _ (vecAt_mem h2.2.1))
      (h1.2.2.symm.trans h2.2.2)
    unfold vecAt at e
    rw [List.getD_eq_getElem _ _ h1.2.1, List.getD_eq_getElem _ _ h2.2.1] at e
    exact (hV.1.getElem_inj_iff).1 e

/-- table lookup in a packed table with 10-bit entries -/
@[expose] def look (T p : ℕ) : ℕ := (T >>> (10 * p)) % 1024

@[expose] noncomputable def chkAct (V : List ℕ) (CN T : ℕ) : Bool :=
  (List.range V.length).all fun p =>
    Nat.blt (look T p) V.length && Nat.beq (vecB ThS.rm (vecAt V p) CN) (vecAt V (look T p))

theorem rel_of_chk (V : List ℕ) (hV : VOK V) (M : J) (CN T : ℕ) (hM : 𝕄 M = pkMat CN)
    (h : chkAct V CN T = true) :
    ∀ p, (JAct V hV).dom p → (JAct V hV).rel M p (look T p) := by
  intro p hp
  have h1 := List.all_eq_true.1 h p (List.mem_range.2 hp)
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1
  refine ⟨hp, h1.1, ?_⟩
  rw [hM, ← pkVec_vecB hkC, h1.2]

end CFSG.LeanEval.Ore.Th3B
