module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsPair
public import LeanEval.Ore.Sporadic.CertKitBig.ForcedS
public import LeanEval.Ore.Sporadic.Fi24Big.FixT
public import LeanEval.Ore.Sporadic.Fi24Big.BulkSurv2

/-!
# Fi24' × CertKitBig: non-conjugacy by a transporter search with restricted candidate lists

`nonconj_of_search_fx`: like `nonconj_of_search`, but the candidates of a level `i` with `SS i = some S`
are the nodes through the points of `S ⊇ Fix(g₂'^e)` (`b_i ∈ Fix(g₁'^e)`), see `forcedTsS`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th
  CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000


/-- the relabelled action of a letter word on a point -/
theorem app_img_wordElt {w : List ℕ} (hw : ∀ l ∈ w, l < 26) {a : ℕ} (ha : a < 306936) :
    app (fi24T.img (wordElt w)) a = piF (evS w.reverse (piF a)) := by
  rw [Fi24Tables.app_img fi24T _ ha]
  have e : app fi24T.π⁻¹ a = piF a := by
    show app piP⁻¹ a = piF a
    rw [piP_inv, app_piP ha, piF_eq]
  rw [e, idx_wordElt_ev _ hw _ (piF_lt ha), ← evS_reverse _ hw _ (piF_lt ha)]
  have hlt2 : evS w.reverse (piF a) < 306936 := by
    rw [evS_reverse _ hw _ (piF_lt ha)]; exact (apWord_ev _ hw _ (piF_lt ha)).2
  show app piP _ = _
  rw [app_piP hlt2]
  simp only [piF_eq]

theorem wordElt_flatten_replicate (k : ℕ) (w : List ℕ) :
    wordElt (List.flatten (List.replicate k w)) = wordElt w ^ k := by
  induction k with
  | zero => simp [wordElt_nil]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wordElt_append, ih, pow_succ']

/-- the fixed points of `g₂'^e` (`g₂' = wordElt rw2`, `cw2 = []`) lie in `F` (exact count + members) -/
theorem hS_of_fix {rw2 : List ℕ} (hr2 : ∀ l ∈ rw2, l < 26) {cs2 : List PA}
    (hv2 : (Fi24Tables.pathR fi24_checks).Valid cs2)
    (hb2 : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev cs2 j =
      piF (evS ([] ++ rw2 ++ invW []).reverse cb[j]!))
    (e : ℕ) {W : List ℕ} (hW : ∀ l ∈ W, l < 26) (hWe : wordElt W = wordElt rw2 ^ e) {c : ℕ}
    (hfix : fixOK (planeL CFSG.KD.Fi24Net.NW) W c = true) (F : List ℕ) (hnd : F.Nodup)
    (hlen : F.length = c) (hF : ∀ a ∈ F, a < 306936 ∧ piF (evS W.reverse (piF a)) = a) :
    ∀ z < 306936, app ((Fi24Tables.pathR fi24_checks).perm cs2 ^ e) z = z → z ∈ F := by
  have hbase := hbase_word rw2 [] hr2 (by simp) hb2
  have hτ := Fi24Tables.perm_eq_img fi24_checks _ hv2 hbase
  have h1 : wordElt [] * wordElt rw2 * (wordElt [])⁻¹ = wordElt rw2 := by simp [wordElt_nil]
  rw [h1] at hτ
  intro z hz hfz
  refine hF_of_fix (wordElt W) hW rfl hfix F hnd hlen
    (fun a ha => ⟨(hF a ha).1, by rw [app_img_wordElt hW (hF a ha).1]; exact (hF a ha).2⟩) z hz ?_
  rw [hWe, img_pow, ← hτ]; exact hfz

namespace Fi24Tables

variable {T : Fi24Tables} (C : T.Checks)

/-- the search configuration with restricted candidate lists -/
@[expose] def cfgFS (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (SS : ℕ → Option (List ℕ))
    (cg cg2 : List PA) : Cfg 306936 6 (List PA) where
  E := pathEnc (pathR C)
  lab := T.labC
  Ts := forcedTsS (pathR C) cg2 frc SS T.pos
  ord := ord
  cg := cg
  cg2 := cg2
  FX := []
  FXs := FXs

theorem setupFS (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (SS : ℕ → Option (List ℕ))
    {cg cg2 : List PA} (hg : (pathR C).Valid cg) (hg2 : (pathR C).Valid cg2)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧ app ((pathR C).perm cg ^ e) j = i)
    (hSS : ∀ i < 6, ∀ S, SS i = some S → ∃ e, app ((pathR C).perm cg ^ e) i = i ∧
      ∀ z < 306936, app ((pathR C).perm cg2 ^ e) z = z → z ∈ S) :
    Setup (GpR T.π) ((pathR C).perm cg) ((pathR C).perm cg2) (cfgFS C ord FXs frc SS cg cg2) where
  hmn := by norm_num
  FX_spec := by intro fp hfp; simp [cfgFS] at hfp
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := labC_inv C
  Ts_mem := fun i hi x t ht => forcedTsS_mem (pathR C) cg2 frc SS T.pos hi x ht
  cover := forced_coverS (pathR C) (by norm_num) ⟨hg, rfl⟩ ⟨hg2, rfl⟩ frc SS T.pos hfrc hSS
    (fun i hi k hk => C.posC i hi k hk) (chain C).1
  base := (chain C).2.1

end Fi24Tables

open Fi24Tables in
/-- **Non-conjugacy by a transporter search with restricted candidate lists.** -/
theorem nonconj_of_search_fx (rw1 cw1 rw2 cw2 : List ℕ)
    (hr1 : ∀ l ∈ rw1, l < 26) (hc1 : ∀ l ∈ cw1, l < 26)
    (hr2 : ∀ l ∈ rw2, l < 26) (hc2 : ∀ l ∈ cw2, l < 26)
    {cs cs2 : List PA} (hv : (pathR fi24_checks).Valid cs) (hv2 : (pathR fi24_checks).Valid cs2)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw1 ++ rw1 ++ invW cw1).reverse cb[j]!))
    (hb2 : ∀ j < 6, (pathR fi24_checks).ev cs2 j = piF (evS (cw2 ++ rw2 ++ invW cw2).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (SS : ℕ → Option (List ℕ))
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (hSS : ∀ i < 6, ∀ S, SS i = some S → ∃ e, (fun z => (pathR fi24_checks).ev cs z)^[e] i = i ∧
      ∀ z < 306936, app ((pathR fi24_checks).perm cs2 ^ e) z = z → z ∈ S)
    (hsub : (cfgFS fi24_checks ord FXs frc SS cs cs2).sub 6 0 [] = 0) :
    ¬ IsConj (wordElt rw1) (wordElt rw2) := by
  intro hconj
  set g1 : J := wordElt cw1 * wordElt rw1 * (wordElt cw1)⁻¹ with hg1
  set g2 : J := wordElt cw2 * wordElt rw2 * (wordElt cw2)⁻¹ with hg2
  have hc : IsConj g1 g2 := by
    obtain ⟨u, hu⟩ := isConj_iff.1 hconj
    rw [isConj_iff]
    refine ⟨wordElt cw2 * u * (wordElt cw1)⁻¹, ?_⟩
    rw [hg1, hg2, ← hu]
    group
  have hbase1 := hbase_word rw1 cw1 hr1 hc1 hb
  have hbase2 := hbase_word rw2 cw2 hr2 hc2 hb2
  have hτ1 := perm_eq_img fi24_checks g1 hv hbase1
  have hτ2 := perm_eq_img fi24_checks g2 hv2 hbase2
  have hit : ∀ e z, z < 306936 → (fun w => (pathR fi24_checks).ev cs w)^[e] z =
      app ((pathR fi24_checks).perm cs ^ e) z := fun e z hz =>
    iter_ev (D := pathR fi24_checks) (cg2 := cs) ⟨hv, rfl⟩ e z hz
  have hG1 : (pathR fi24_checks).perm cs ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs hv
  have hG2 : (pathR fi24_checks).perm cs2 ∈ GpR fi24T.π := (pathR fi24_checks).perm_mem cs2 hv2
  have S := setupFS fi24_checks ord FXs frc SS hv hv2 (fwd_frc fi24_checks g1 hv frc hbase1 hfrc)
    (by
      intro i hi S hS
      obtain ⟨e, he, hz⟩ := hSS i hi S hS
      exact ⟨e, by rw [← hit e i (by omega)]; exact he, hz⟩)
  have hnc := not_conj_of_sub hG1 hG2 S hsub
  apply hnc
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  rw [isConj_iff]
  refine ⟨⟨fi24T.img u, fi24T.img_mem u⟩, ?_⟩
  apply Subtype.ext
  show fi24T.img u * (pathR fi24_checks).perm cs * (fi24T.img u)⁻¹ = (pathR fi24_checks).perm cs2
  have hinv : fi24T.img u⁻¹ = (fi24T.img u)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← fi24T.img_mul, inv_mul_cancel, img_one]
  rw [hτ1, hτ2, ← hinv, ← fi24T.img_mul, ← fi24T.img_mul, hu]

end CFSG.LeanEval.Ore.Fi24S
