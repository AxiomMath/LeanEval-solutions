module

public import LeanEval.Ore.Sporadic.HNE.Cls1
public import LeanEval.Ore.Sporadic.HNE.ZCentD

set_option maxRecDepth 100000

/-!
# `C(2B)`: centralisers of class representatives given as words in `h1, h2`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier

/-- the two generators of `E4`, extended by `1` -/
@[expose] noncomputable def hE (i : ℕ) : E4 := if i = 0 then g0 else if i = 1 then g1 else 1

theorem coe_hE (i : ℕ) : ((hE i : E4) : JH) = hg4 i := by
  unfold hE hg4
  split_ifs <;> rfl

theorem coe_letterVal (l : ℤ) : ((letterVal hE l : E4) : JH) = letterVal hg4 l := by
  unfold letterVal
  split_ifs
  · exact coe_hE _
  · rw [Subgroup.coe_inv, coe_hE]

theorem coe_evalWord (w : List ℤ) : ((evalWord hE w : E4) : JH) = evalWord hg4 w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [evalWord_cons, evalWord_cons, Subgroup.coe_mul, coe_letterVal, ih]

/-- index of a letter among the 12 letters of the trees -/
@[expose] def lidx (l : ℤ) : ℕ := if 0 < l then 2 * (l.toNat - 1) else 2 * ((-l).toNat - 1) + 1

/-- pointwise evaluation of a word -/
@[expose] def wordEv (w : List ℤ) (p : ℕ) : ℕ := w.foldr (fun l x => Lt4 LTab (lidx l) x) p

/-- the letters used (`±1, ±2`) -/
@[expose] def okLetter (l : ℤ) : Prop := l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2

theorem lidx_lt {l : ℤ} (h : okLetter l) : lidx l < 4 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem Lt_zero {p : ℕ} (hp : p < 1920) : Lt4 LTab 0 p = dg 11 PT0 p := by
  have hd := def_ok
  unfold chkDef at hd
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at hd
  have := (hd 0 (by norm_num)).2 p hp
  simpa using this

theorem Lt_two {p : ℕ} (hp : p < 1920) : Lt4 LTab 2 p = dg 11 PT1 p := by
  have hd := def_ok
  unfold chkDef at hd
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at hd
  have := (hd 1 (by norm_num)).2 p hp
  simpa using this

theorem Lt_inv_eq {σ : P 1920} {l : ℕ} (hl : l < 12) (h : ∀ p < 1920, Lt4 LTab l p = app σ p) :
    ∀ p < 1920, Lt4 LTab (l ^^^ 1) p = app σ⁻¹ p := by
  intro p hp
  have hx : (l ^^^ 1) ^^^ 1 = l := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have e : app σ (Lt4 LTab (l ^^^ 1) p) = p := by
    have := let_inv (l ^^^ 1) (xor_lt l hl) p hp
    rw [hx] at this
    rw [← h _ (let_lt _ (xor_lt l hl) p hp)]
    exact this
  calc Lt4 LTab (l ^^^ 1) p = app σ⁻¹ (app σ (Lt4 LTab (l ^^^ 1) p)) := (app_inv_app σ _).symm
    _ = app σ⁻¹ p := by rw [e]

theorem app_letter {l : ℤ} (hl : okLetter l) {p : ℕ} (hp : p < 1920) :
    app (rho4 (letterVal hE l)) p = Lt4 LTab (lidx l) p := by
  have h0 : ∀ p < 1920, Lt4 LTab 0 p = app (rho4 g0) p := fun p hp => by
    rw [Lt_zero hp, app_P0 hp]
  have h2 : ∀ p < 1920, Lt4 LTab 2 p = app (rho4 g1) p := fun p hp => by
    rw [Lt_two hp, app_P1 hp]
  rcases hl with rfl | rfl | rfl | rfl
  · simp only [letterVal, lidx, hE]
    simp
    exact (h0 p hp).symm
  · simp only [letterVal, lidx, hE]
    simp
    have := Lt_inv_eq (by norm_num : 0 < 12) h0 p hp
    simpa using this.symm
  · simp only [letterVal, lidx, hE]
    simp
    exact (h2 p hp).symm
  · simp only [letterVal, lidx, hE]
    simp
    have := Lt_inv_eq (by norm_num : 2 < 12) h2 p hp
    simpa using this.symm

theorem wordEv_lt : ∀ (w : List ℤ), (∀ l ∈ w, okLetter l) → ∀ p < 1920, wordEv w p < 1920
  | [], _, p, hp => hp
  | l :: w, hw, p, hp => by
    have hl := hw l (by simp)
    have h4 := lidx_lt hl
    have ih := wordEv_lt w (fun l' hl' => hw l' (by simp [hl'])) p hp
    exact let_lt _ (by omega) _ ih

theorem app_word : ∀ (w : List ℤ), (∀ l ∈ w, okLetter l) → ∀ p < 1920,
    app (rho4 (evalWord hE w)) p = wordEv w p
  | [], _, p, hp => by simp [evalWord, wordEv, app_one]
  | l :: w, hw, p, hp => by
    have hl := hw l (by simp)
    have hw' : ∀ l ∈ w, okLetter l := fun l' hl' => hw l' (by simp [hl'])
    rw [evalWord_cons, map_mul, app_mul, app_word w hw' p hp,
      app_letter hl (wordEv_lt w hw' p hp)]
    rfl

end CFSG.LeanEval.Ore.HNE
