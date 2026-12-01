module

public import LeanEval.Ore.Sporadic.Fi24K.Witness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24ThreeClasses
public import Certificates.Kernel.Sporadic.Fi24OrbL.Bridge
public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import CFSG.Certificates.Kernel.Spor.Fi24BaseSound
public import CFSG.Certificates.Kernel.Spor.Fi24NetPtSound

/-!
# Fi24' S3: kernel-cheap conjugacy witnesses for Fi23 words

`S3_bridge`: if the corpus bitset/Benes evaluator `eqB (letN NW)` accepts `x · liftWord w = g · x` on the six
chain base points (words in the 26 chain letters), then the Fi23 word `w`, seen in `M ≤ J`, is conjugate to
`wordElt g`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.LeanEval.Ore.Fi24K

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

/-- Fi24 integer letter to chain-letter index -/
@[expose] def zl (z : ℤ) : ℕ := if 0 < z then 2 * (z.natAbs - 1) else 2 * (z.natAbs - 1) + 1

/-- chain-letter index to Fi24 integer letter -/
@[expose] def l2z (l : ℕ) : ℤ := if l % 2 = 0 then ((l / 2 + 1 : ℕ) : ℤ) else -((l / 2 + 1 : ℕ) : ℤ)

theorem zl_l2z (l : ℕ) : zl (l2z l) = l := by
  unfold zl l2z
  by_cases h : l % 2 = 0
  · simp only [h, if_true]
    have : 0 < ((l / 2 + 1 : ℕ) : ℤ) := by positivity
    simp only [this, if_true, Int.natAbs_natCast]
    omega
  · simp only [h, if_false]
    have : ¬ (0 < -((l / 2 + 1 : ℕ) : ℤ)) := by omega
    simp only [this, if_false, Int.natAbs_neg, Int.natAbs_natCast]
    omega

theorem l2z_abs {l : ℕ} (hl : l < 26) : 1 ≤ (l2z l).natAbs ∧ (l2z l).natAbs ≤ 13 := by
  unfold l2z
  by_cases h : l % 2 = 0
  · simp only [h, if_true, Int.natAbs_natCast]; omega
  · simp only [h, if_false, Int.natAbs_neg, Int.natAbs_natCast]; omega

/-- the kernel-evaluable letter table -/
@[expose] noncomputable def Tn (z : ℤ) (q : ℕ) : ℕ :=
  CFSG.KC.Fi24NetPt.letN CFSG.KD.Fi24Net.NW (zl z) q

theorem hT {z : ℤ} (h1 : 1 ≤ z.natAbs) (h2 : z.natAbs ≤ 13) {q : ℕ} (hq : q < 306936) :
    idx 306936 (genLetterG z) q = Tn z q := by
  rw [idx_genLetterG h1 h2 hq]
  have hl : zl z < 26 := by unfold zl; split_ifs <;> omega
  unfold letterT Tn
  rw [CFSG.KS.Fi24NetPt.letN_eq]
  exact CertificateChecks.KernelFi24OrbL.letters_LN _ hl q hq

theorem evalW_Tn (w : List ℤ) (p : ℕ) (hw : ∀ z ∈ w, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13) :
    evalW Tn w p = CFSG.KC.Fi24Base.apF (CFSG.KC.Fi24NetPt.letN CFSG.KD.Fi24Net.NW) (w.map zl) p := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have ih' := ih (fun z' hz' => hw z' (List.mem_cons_of_mem _ hz'))
    have hl : zl z < 26 := by
      have := hw z List.mem_cons_self
      unfold zl; split_ifs <;> omega
    show Tn z (evalW Tn w p) = _
    rw [List.map_cons, CFSG.KS.Fi24Base.apF_cons, CFSG.KS.Fi24Base.letF_of_lt hl, ← ih']
    rfl

theorem wordElt_eq (w : List ℕ) :
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt w = extWord (w.map l2z) := by
  induction w with
  | nil => simp [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt, extWord, wordG]
  | cons l w ih =>
    unfold CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons]
    unfold extWord wordG
    rw [List.map_cons, List.prod_cons]
    congr 1
    unfold pairG genLetterG l2z
    by_cases h : l % 2 = 0
    · have h0 : 0 < ((l / 2 + 1 : ℕ) : ℤ) := by positivity
      simp only [h, if_true, h0, Int.natAbs_natCast]
      rfl
    · have h0 : ¬ (0 < -((l / 2 + 1 : ℕ) : ℤ)) := by omega
      simp only [h, if_false, h0, Int.natAbs_neg, Int.natAbs_natCast]
      rfl

theorem l2z_zl {z : ℤ} (h1 : 1 ≤ z.natAbs) (h2 : z.natAbs ≤ 13) : l2z (zl z) = z := by
  unfold zl l2z
  by_cases hz : 0 < z
  · have e1 : (2 * (z.natAbs - 1)) % 2 = 0 := by omega
    have e2 : 2 * (z.natAbs - 1) / 2 + 1 = z.natAbs := by omega
    simp only [hz, if_true, e1, e2]
    omega
  · have e1 : ¬ (2 * (z.natAbs - 1) + 1) % 2 = 0 := by omega
    have e2 : (2 * (z.natAbs - 1) + 1) / 2 + 1 = z.natAbs := by omega
    simp only [hz, if_false, e1, e2]
    omega

theorem eqB_eval {wu wv : List ℤ} (hu : ∀ z ∈ wu, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13)
    (hv : ∀ z ∈ wv, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13)
    (h : CFSG.KC.Fi24Base.eqB (CFSG.KC.Fi24NetPt.letN CFSG.KD.Fi24Net.NW) (wu.map zl) (wv.map zl) = true) :
    ∀ t < chainBase.size, evalW Tn wu chainBase[t]! = evalW Tn wv chainBase[t]! := by
  have hB : chainBase.toList = [0, 305530, 5604, 221549, 266275, 186844] := rfl
  unfold CFSG.KC.Fi24Base.eqB at h
  rw [CFSG.KS.Fi24Base.eqL_eq, hB] at h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  intro t ht
  have hs : chainBase.size = 6 := rfl
  rw [hs] at ht
  rw [evalW_Tn _ _ hu, evalW_Tn _ _ hv]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  interval_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- **S3 bridge for words in the 26 chain letters.** -/
theorem S3_of_eqB (wk wg wx : List ℕ) (hk : ∀ l ∈ wk, l < 26) (hg : ∀ l ∈ wg, l < 26)
    (hx : ∀ l ∈ wx, l < 26)
    (h : CFSG.KC.Fi24Base.eqB (CFSG.KC.Fi24NetPt.letN CFSG.KD.Fi24Net.NW) (wx ++ wk) (wg ++ wx) = true) :
    IsConj (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt wk)
      (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt wg) := by
  have rng : ∀ {w : List ℕ}, (∀ l ∈ w, l < 26) → ∀ z ∈ w.map l2z, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13 := by
    intro w hw z hz
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
    exact l2z_abs (hw l hl)
  have mz : ∀ {w : List ℕ}, (∀ l ∈ w, l < 26) → (w.map l2z).map zl = w := by
    intro w hw
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun l hl => ?_
    exact zl_l2z l
  rw [wordElt_eq, wordElt_eq]
  refine isConj_of_eval Tn (wk.map l2z) (wg.map l2z) (wx.map l2z) ?_ ?_
  · intro z hz q hq
    simp only [List.mem_append] at hz
    have := hz.elim (fun h' => h'.elim (rng hx z) (rng hk z)) (rng hg z)
    exact hT this.1 this.2 hq
  · refine eqB_eval ?_ ?_ ?_
    · intro z hz
      simp only [List.mem_append] at hz
      exact hz.elim (rng hx z) (rng hk z)
    · intro z hz
      simp only [List.mem_append] at hz
      exact hz.elim (rng hg z) (rng hx z)
    · rw [List.map_append, List.map_append, mz hx, mz hk, mz hg]
      exact h

theorem liftWord_range (w : List ℕ) : ∀ z ∈ liftWord w, 1 ≤ z.natAbs ∧ z.natAbs ≤ 13 := by
  intro z hz
  have h0 : ∀ z ∈ localWords[0]!, 3 ≤ z.natAbs ∧ z.natAbs ≤ 13 := by decide +kernel
  have h1 : ∀ z ∈ localWords[1]!, 3 ≤ z.natAbs ∧ z.natAbs ≤ 13 := by decide +kernel
  unfold liftWord at hz
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hz
  split_ifs at hx
  · have := h0 z hx; omega
  · have := h1 z hx; omega

/-- **S3 bridge for Fi23 words.** The Fi23 word `w`, seen in `M ≤ J`, is conjugate to `wordElt wg` once the
corpus evaluator accepts `x · liftWord w = g · x` on the base points. -/
theorem S3_fi23 (w : List ℕ) (wg wx : List ℕ) (hg : ∀ l ∈ wg, l < 26) (hx : ∀ l ∈ wx, l < 26)
    (h : CFSG.KC.Fi24Base.eqB (CFSG.KC.Fi24NetPt.letN CFSG.KD.Fi24Net.NW)
      (wx ++ (liftWord w).map zl) (wg ++ wx) = true) :
    IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ w) : M) : J)
      (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt wg) := by
  have e : fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ w) = liftM w := by
    rw [← fi23EquivM_liftM, MulEquiv.symm_apply_apply]
  have hk : ∀ l ∈ (liftWord w).map zl, l < 26 := by
    intro l hl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
    have := liftWord_range w z hz
    unfold zl; split_ifs <;> omega
  have key := S3_of_eqB ((liftWord w).map zl) wg wx hk hg hx h
  rw [wordElt_eq] at key
  have em : ((liftWord w).map zl).map l2z = liftWord w := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (liftWord w)]
    refine List.map_congr_left fun z hz => ?_
    have := liftWord_range w z hz
    exact l2z_zl this.1 this.2
  rw [em] at key
  rw [e, liftM_val]
  exact key

end CFSG.LeanEval.Ore.Fi24S3
