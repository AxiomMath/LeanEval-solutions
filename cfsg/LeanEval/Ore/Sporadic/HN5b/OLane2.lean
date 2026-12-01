module

public import LeanEval.Ore.Sporadic.HN5b.OLaneTab
public import LeanEval.Ore.Sporadic.HN5b.OConjW

/-!
# Lane images of positive words via the chunked tables, and the group-level reduction to positive words
-/

public section

set_option maxRecDepth 400000

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.HNOddCore CFSG.KC.Benes
  CFSG.KC.YModel CFSG.KC.YModel.Sch FixKit

theorem perm_NA : ∀ r < 1539000, benesPerm 21 Om.NA0 r = (Om.alpha >>> (32 * r + 32 * 0)) % 2 ^ 21 :=
  (net_good (by decide) (by decide) (Om.hz_tab Om.alpha_high) Om.netA_ok).2

theorem perm_NB : ∀ r < 1539000, benesPerm 21 Om.NB0 r = (Om.beta >>> (32 * r + 32 * 0)) % 2 ^ 21 :=
  (net_good (by decide) (by decide) (Om.hz_tab Om.beta_high) Om.netB_ok).2

theorem lookA_eq {p : ℕ} (hp : p < 1539000) : Om.lookC Om.chunksA p = benesPerm 21 Om.NA0 p := by
  rw [perm_NA p hp]
  exact Om.look_eq Om.alpha hp

theorem lookB_eq {p : ℕ} (hp : p < 1539000) : Om.lookC Om.chunksB p = benesPerm 21 Om.NB0 p := by
  rw [perm_NB p hp]
  exact Om.look_eq Om.beta hp

theorem laneStep_lt {l p : ℕ} (hp : p < 1539000) : laneStep l p < 1539000 := by
  unfold laneStep
  split_ifs
  · exact Om.good_NA.lt hp
  · exact Om.good_NA.inv_lt hp
  · exact Om.good_NB.lt hp
  · exact Om.good_NB.inv_lt hp

theorem stepP_eq {l p : ℕ} (hl : l = 0 ∨ l = 2) (hp : p < 1539000) : Om.stepP p l = laneStep l p := by
  unfold Om.stepP laneStep
  rcases hl with rfl | rfl
  · simp [lookA_eq hp]
  · simp [lookB_eq hp]

theorem lookWord_cons (l : ℕ) (w : List ℕ) (i : ℕ) :
    Om.lookWord (l :: w) i = Om.stepP (Om.lookWord w i) l := by
  unfold Om.lookWord
  rw [Om.foldS_eq, Om.foldS_eq, List.reverse_cons, List.foldl_append]
  rfl

theorem lookWord_eq : ∀ (v : List ℕ), (∀ l ∈ v, l = 0 ∨ l = 2) → ∀ i, i < 1539000 →
    Om.lookWord v i = laneWord v i ∧ laneWord v i < 1539000 := by
  intro v
  induction v with
  | nil => intro _ i hi; exact ⟨by simp [Om.lookWord, Om.foldS, laneWord], by simpa [laneWord] using hi⟩
  | cons l w ih =>
    intro hv i hi
    have hl := hv l (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => hv x (by simp [hx])) i hi
    have e : laneWord (l :: w) i = laneStep l (laneWord w i) := by simp [laneWord]
    rw [e, lookWord_cons, h1, stepP_eq hl h2]
    exact ⟨rfl, laneStep_lt h2⟩

end HN5b
