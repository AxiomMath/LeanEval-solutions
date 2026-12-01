module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.N0_
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P80_81b.Fix
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- variant of `hS_of_fix` with the membership of `F` checked through the path code `cs2`
(`cw2 = []`, `rw2` any word with `wordElt W = wordElt rw2 ^ e`) -/
theorem hS_of_fix' {rw2 : List ℕ} (hr2 : ∀ l ∈ rw2, l < 26) {cs2 : List PA}
    (hv2 : (Fi24Tables.pathR fi24_checks).Valid cs2)
    (hb2 : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev cs2 j =
      piF (evS ([] ++ rw2 ++ invW []).reverse cb[j]!))
    (e : ℕ) {W : List ℕ} (hW : ∀ l ∈ W, l < 26) (hWe : wordElt W = wordElt rw2 ^ e) {c : ℕ}
    (hfix : fixOK (planeL CFSG.KD.Fi24Net.NW) W c = true) (F : List ℕ) (hnd : F.Nodup)
    (hlen : F.length = c)
    (hF : ∀ a ∈ F, a < 306936 ∧
      (fun z => (Fi24Tables.pathR fi24_checks).ev cs2 z)^[e] a = a) :
    ∀ z < 306936, app ((Fi24Tables.pathR fi24_checks).perm cs2 ^ e) z = z → z ∈ F := by
  have hbase := hbase_word rw2 [] hr2 (by simp) hb2
  have hτ := Fi24Tables.perm_eq_img fi24_checks _ hv2 hbase
  have h1 : wordElt [] * wordElt rw2 * (wordElt [])⁻¹ = wordElt rw2 := by simp [wordElt_nil]
  rw [h1] at hτ
  have hcard : Nat.card {x : Fin 306936 // (wordElt rw2 ^ e) • x = x} = c := by
    rw [← hWe]; exact CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound hW hfix
  have himg : ∀ y, app (fi24T.img (wordElt rw2 ^ e)) y =
      app ((Fi24Tables.pathR fi24_checks).perm cs2 ^ e) y := by
    intro y; rw [img_pow, ← hτ]
  have hF' := hF_of_card (wordElt rw2 ^ e) hcard F hnd hlen (fun a ha => by
    obtain ⟨h1, h2⟩ := hF a ha
    refine ⟨h1, ?_⟩
    rw [himg, ← iter_ev (D := Fi24Tables.pathR fi24_checks) (cg2 := cs2) ⟨hv2, rfl⟩ e a h1]; exact h2)
  intro z hz hfz
  exact hF' z hz (by rw [himg]; exact hfz)


theorem P80_81b_valid : (Fi24Tables.pathR fi24_checks).Valid P80_81b_cs := valid_of_chk (by decide +kernel)
theorem P80_81b_valid2 : (Fi24Tables.pathR fi24_checks).Valid P80_81b_cs2 := valid_of_chk (by decide +kernel)

theorem P80_81b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P80_81b_cs j =
    piF (evS (P80_81b_cw1 ++ P80_81b_rw1 ++ invW P80_81b_cw1).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P80_81b_hb2 : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P80_81b_cs2 j =
    piF (evS ([] ++ P80_81b_rw2 ++ invW []).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P80_81b_hfrc : ∀ i < 6, ∀ e j, P80_81b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev P80_81b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [P80_81b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [P80_81b_frc] at h; done)

theorem P80_81b_hr1 : ∀ l ∈ P80_81b_rw1, l < 26 := by decide
theorem P80_81b_hr2 : ∀ l ∈ P80_81b_rw2, l < 26 := by decide
theorem P80_81b_hc1 : ∀ l ∈ P80_81b_cw1, l < 26 := by decide

theorem P80_81b_hW (e : ℕ) : ∀ l ∈ List.flatten (List.replicate (5 * e) P80_81b_rw1), l < 26 := by
  intro l hl
  simp only [List.mem_flatten, List.mem_replicate] at hl
  obtain ⟨_, ⟨_, rfl⟩, hl⟩ := hl
  exact P80_81b_hr1 l hl

theorem P80_81b_hWe (e : ℕ) :
    wordElt (List.flatten (List.replicate (5 * e) P80_81b_rw1)) = wordElt P80_81b_rw2 ^ e := by
  have : P80_81b_rw2 = List.flatten (List.replicate 5 P80_81b_rw1) := rfl
  rw [this, wordElt_pow, wordElt_pow, ← pow_mul]

theorem P80_81b_hS (e : ℕ) {c : ℕ} (hfix : fixOK (planeL CFSG.KD.Fi24Net.NW)
      (List.flatten (List.replicate (5 * e) P80_81b_rw1)) c = true) (F : List ℕ) (hnd : F.Nodup)
    (hlen : F.length = c) (hF : F.all (fixChk P80_81b_cs2 e) = true) :
    ∀ z < 306936, app ((Fi24Tables.pathR fi24_checks).perm P80_81b_cs2 ^ e) z = z → z ∈ F :=
  hS_of_fix' P80_81b_hr2 P80_81b_valid2 P80_81b_hb2 e (P80_81b_hW e) (P80_81b_hWe e) hfix F hnd hlen
    (fun a ha => fixChk_spec (List.all_eq_true.1 hF a ha))

theorem P80_81b_hSS : ∀ i < 6, ∀ S, P80_81b_SS i = some S → ∃ e,
    (fun z => (Fi24Tables.pathR fi24_checks).ev P80_81b_cs z)^[e] i = i ∧
      ∀ z < 306936, app ((Fi24Tables.pathR fi24_checks).perm P80_81b_cs2 ^ e) z = z → z ∈ S := by
  intro i hi S hS
  interval_cases i
  · simp only [P80_81b_SS] at hS
    simp at hS; subst hS
    exact ⟨2, by decide +kernel, P80_81b_hS 2 P80_81b_fixok2 _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩
  all_goals first
    | (simp only [P80_81b_SS] at hS; simp at hS; subst hS
       first
       | exact ⟨8, by decide +kernel, P80_81b_hS 8 P80_81b_fixok8 _ (by decide +kernel)
           (by decide +kernel) (by decide +kernel)⟩
       | exact ⟨12, by decide +kernel, P80_81b_hS 12 P80_81b_fixok12 _ (by decide +kernel)
           (by decide +kernel) (by decide +kernel)⟩)
    | (exfalso; simp [P80_81b_SS] at hS; done)

theorem P80_81b_nc : ¬ IsConj (wordElt P80_81b_rw1) (wordElt P80_81b_rw2) :=
  nonconj_of_search_fx P80_81b_rw1 P80_81b_cw1 P80_81b_rw2 [] P80_81b_hr1 P80_81b_hc1
    P80_81b_hr2 (by simp) P80_81b_valid P80_81b_valid2 P80_81b_hb P80_81b_hb2 24 1 P80_81b_frc
    P80_81b_SS P80_81b_hfrc P80_81b_hSS P80_81b_N0_

end CFSG.LeanEval.Ore.Fi24S
