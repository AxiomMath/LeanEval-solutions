module

public import LeanEval.Ore.Sporadic.Local.CyclicLyFix

/-!
# Ly: a register-program checker over the `a, b` alphabet (`seedFam`)

A program is a list of ops; op `k` appends register `k`.  The packed run `runP` and the group run `runG`
are related by the invariant `Inv`: every register `r` is valid and `mat (G r) = toMat (U (P r))`.
Out-of-range reads give the identity.  Equal packed registers give equal group elements; a power
of a register equal to `ONE` gives a power of the group element equal to `1`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Prog

open CFSG.KC.Ord CFSG.KD.OrdLy CFSG.KS.SporSch.LyM CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic.LyFix

local notation "U" X:max => unpackL 111 12 1332 X

inductive Op
  | word (w : List Int)
  | mul (i j : Nat)
  | pow (i n : Nat)

@[expose] noncomputable def PK (w : List Int) : Nat := wordR 5 12 1332 111 8 L H CM RM GS GSI ONE w

@[expose] noncomputable def stepP (r : List Nat) : Op → List Nat
  | .word w => r ++ [PK w]
  | .mul i j => r ++ [mul (r.getD i ONE) (r.getD j ONE)]
  | .pow i n => r ++ [powR 5 12 1332 111 8 L H CM RM ONE (r.getD i ONE) n]

@[expose] noncomputable def stepG (r : List J) : Op → List J
  | .word w => r ++ [evalWord seedFam w]
  | .mul i j => r ++ [r.getD i 1 * r.getD j 1]
  | .pow i n => r ++ [r.getD i 1 ^ n]

@[expose] noncomputable def runP (p : List Op) : List Nat := p.foldl stepP []
@[expose] noncomputable def runG (p : List Op) : List J := p.foldl stepG []

def Inv (rp : List Nat) (rg : List J) : Prop :=
  rp.length = rg.length ∧ ∀ k, vld (rp.getD k ONE) = true ∧ mat (rg.getD k 1) = toMat 5 111 (U (rp.getD k ONE))

theorem mat_word (w : List Int) : vld (PK w) = true ∧ mat (evalWord seedFam w) = toMat 5 111 (U (PK w)) := by
  obtain ⟨hG, vG⟩ := CertificateChecks.KernelLyDih.wordE w
  have rep : RepM (lySeedWordM w) (evalWord seedFam w) := repM_evalWordM repM_seedM repM_seedMInv w
  refine ⟨vG, ?_⟩
  unfold RepM at rep
  rw [← rep, hG]
  rfl

theorem inv_nil : Inv [] [] := by
  refine ⟨rfl, fun k => ?_⟩
  simp only [List.getD_nil]
  exact ⟨by decide +kernel, by rw [mat_one, tM_one]⟩

theorem inv_step {rp : List Nat} {rg : List J} (h : Inv rp rg) (o : Op) : Inv (stepP rp o) (stepG rg o) := by
  obtain ⟨hl, hk⟩ := h
  have key : ∀ (a : Nat) (b : J), vld a = true → mat b = toMat 5 111 (U a) →
      Inv (rp ++ [a]) (rg ++ [b]) := by
    intro a b va hb
    refine ⟨by simp [hl], fun k => ?_⟩
    by_cases hk' : k < rp.length
    · rw [List.getD_append _ _ _ _ hk', List.getD_append _ _ _ _ (hl ▸ hk')]
      exact hk k
    · by_cases he : k = rp.length
      · subst he
        rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (le_of_eq hl.symm)]
        simp [hl]
        exact ⟨va, hb⟩
      · have h1 : rp.length + 1 ≤ k := by omega
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
        exact ⟨by decide +kernel, by rw [mat_one, tM_one]⟩
  cases o with
  | word w => exact key _ _ (mat_word w).1 (mat_word w).2
  | mul i j =>
    obtain ⟨vi, mi⟩ := hk i
    obtain ⟨vj, mj⟩ := hk j
    exact key _ _ (mulV vi vj) (by rw [mat_mul, mi, mj, tM_mul vi vj])
  | pow i n =>
    obtain ⟨vi, mi⟩ := hk i
    have := powM_eq consts (hv vi) n
    refine key _ _ this.2 ?_
    rw [mat_pow', mi, ← toMat_powM, this.1]

theorem inv_run (p : List Op) : Inv (runP p) (runG p) := by
  unfold runP runG
  suffices ∀ rp rg, Inv rp rg → Inv (p.foldl stepP rp) (p.foldl stepG rg) from this _ _ inv_nil
  induction p with
  | nil => exact fun _ _ h => h
  | cons o p ih => exact fun rp rg h => ih _ _ (inv_step h o)

theorem eq_of_beq (p : List Op) {i j : Nat}
    (h : Nat.beq ((runP p).getD i ONE) ((runP p).getD j ONE) = true) :
    (runG p).getD i 1 = (runG p).getD j 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  apply mat_injective
  rw [(hk i).2, (hk j).2, Nat.eq_of_beq_eq_true h]

theorem mul_of_beq (p : List Op) {i j k : Nat}
    (h : Nat.beq (mul ((runP p).getD i ONE) ((runP p).getD j ONE)) ((runP p).getD k ONE) = true) :
    (runG p).getD i 1 * (runG p).getD j 1 = (runG p).getD k 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  apply mat_injective
  rw [mat_mul, (hk i).2, (hk j).2, (hk k).2, ← tM_mul (hk i).1 (hk j).1, Nat.eq_of_beq_eq_true h]

theorem pow_of_beq (p : List Op) {i k : Nat} (n : Nat)
    (h : Nat.beq (powR 5 12 1332 111 8 L H CM RM ONE ((runP p).getD i ONE) n) ((runP p).getD k ONE) = true) :
    (runG p).getD i 1 ^ n = (runG p).getD k 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  apply mat_injective
  rw [mat_pow', (hk i).2, (hk k).2, ← toMat_powM, (powM_eq consts (hv (hk i).1) n).1,
    Nat.eq_of_beq_eq_true h]

theorem ne_of_beq (p : List Op) {i j : Nat}
    (h : Bool.not (Nat.beq ((runP p).getD i ONE) ((runP p).getD j ONE)) = true) :
    (runG p).getD i 1 ≠ (runG p).getD j 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  have hb : Nat.beq ((runP p).getD i ONE) ((runP p).getD j ONE) = false := by simpa using h
  intro heq
  apply toMat_ne_of_diffMod5 (X := U ((runP p).getD i ONE)) (Y := U ((runP p).getD j ONE))
  · rw [diffMod5_eq consts (hv (hk i).1) (hv (hk j).1), hb]; rfl
  · rw [← (hk i).2, ← (hk j).2, heq]

theorem eq_one_of_beq (p : List Op) {i : Nat}
    (h : Nat.beq ((runP p).getD i ONE) ONE = true) : (runG p).getD i 1 = 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  apply mat_injective
  rw [(hk i).2, Nat.eq_of_beq_eq_true h, tM_one, mat_one]

theorem ne_one_of_beq (p : List Op) {i : Nat}
    (h : Bool.not (Nat.beq ((runP p).getD i ONE) ONE) = true) : (runG p).getD i 1 ≠ 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  have hb : Nat.beq ((runP p).getD i ONE) ONE = false := by simpa using h
  intro heq
  apply toMat_ne_of_diffMod5 (X := U ((runP p).getD i ONE)) (Y := U ONE)
  · rw [diffMod5_eq consts (hv (hk i).1) (hv vOne), hb]; rfl
  · rw [← (hk i).2, heq, mat_one, tM_one]

theorem pow_one_of_beq (p : List Op) {i : Nat} (n : Nat)
    (h : Nat.beq (powR 5 12 1332 111 8 L H CM RM ONE ((runP p).getD i ONE) n) ONE = true) :
    (runG p).getD i 1 ^ n = 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  apply mat_injective
  rw [mat_pow', (hk i).2, ← toMat_powM, (powM_eq consts (hv (hk i).1) n).1,
    Nat.eq_of_beq_eq_true h, tM_one, mat_one]

theorem mulpow_of_beq (p : List Op) {i j : Nat} (n : Nat)
    (h : Nat.beq (mul ((runP p).getD i ONE) ((runP p).getD j ONE))
      (mul (powR 5 12 1332 111 8 L H CM RM ONE ((runP p).getD j ONE) n) ((runP p).getD i ONE)) = true) :
    (runG p).getD i 1 * (runG p).getD j 1 = (runG p).getD j 1 ^ n * (runG p).getD i 1 := by
  obtain ⟨-, hk⟩ := inv_run p
  have hq := powM_eq consts (hv (hk j).1) n
  apply mat_injective
  rw [mat_mul, mat_mul, mat_pow', (hk i).2, (hk j).2, ← toMat_powM, hq.1,
    ← tM_mul (hk i).1 (hk j).1, ← tM_mul hq.2 (hk i).1, Nat.eq_of_beq_eq_true h]

/-- decode `len` letters from the base-4 number `n`: `0 ↦ a, 1 ↦ b, 2 ↦ b⁻¹, 3 ↦ a⁻¹` -/
@[expose] def decW : Nat → Nat → List Int
  | 0, _ => []
  | len + 1, n => (match n % 4 with | 0 => (1 : Int) | 1 => 2 | 2 => -2 | _ => -1) :: decW len (n / 4)

end CFSG.LeanEval.Ore.LyR3.Prog
