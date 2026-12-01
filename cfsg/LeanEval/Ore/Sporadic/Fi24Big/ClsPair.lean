module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import LeanEval.Ore.Sporadic.Fi24Big.FixT

/-!
# Fi24' × CertKitBig: non-conjugacy of two representatives by an empty transporter search

`nonconj_of_search`: for the conjugates `g₁' = c₁ g₁ c₁⁻¹`, `g₂' = c₂ g₂ c₂⁻¹` (path codes `cs`, `cs2`),
`Cfg.sub 6 0 [] = 0` for `cfgF … cs cs2` (no transporter `y` with `y g₁' = g₂' y`) gives `¬ IsConj g₁ g₂`.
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

/-- base-point agreement of the conjugate `wordElt (cw ++ rw ++ invW cw)` with the path code -/
theorem hbase_word (rw cw : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hcw : ∀ l ∈ cw, l < 26)
    {cs : List PA}
    (hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev cs j =
      piF (evS (cw ++ rw ++ invW cw).reverse cb[j]!)) :
    ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 (wordElt cw * wordElt rw * (wordElt cw)⁻¹) (app fi24T.π⁻¹ j)) := by
  have hW : wordElt cw * wordElt rw * (wordElt cw)⁻¹ = wordElt (cw ++ rw ++ invW cw) := by
    rw [wordElt_append, wordElt_append, wordElt_invW]
  have hWl : ∀ l ∈ cw ++ rw ++ invW cw, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hcw l hl
    · exact hr l hl
    · exact lt26_invW hcw l hl
  intro j hj
  have hpi : app fi24T.π⁻¹ j = cb[j]! := by
    have := fi24T.hπ j hj
    have h2 := congrArg (app fi24T.π⁻¹) this
    rw [app_inv_app] at h2
    rw [← h2]; exact chainBase_eq j hj
  have hlt : cb[j]! < 306936 := by
    interval_cases j <;> decide
  rw [hpi, hW, idx_wordElt_ev _ hWl _ hlt, ← evS_reverse _ hWl _ hlt]
  have hlt2 : evS (cw ++ rw ++ invW cw).reverse cb[j]! < 306936 := by
    rw [evS_reverse _ hWl _ hlt]; exact (apWord_ev _ hWl _ hlt).2
  rw [hb j hj, piF_eq]
  exact (app_piP hlt2).symm

open Fi24Tables in
/-- **Non-conjugacy by an empty transporter search.** -/
theorem nonconj_of_search (rw1 cw1 rw2 cw2 : List ℕ)
    (hr1 : ∀ l ∈ rw1, l < 26) (hc1 : ∀ l ∈ cw1, l < 26)
    (hr2 : ∀ l ∈ rw2, l < 26) (hc2 : ∀ l ∈ cw2, l < 26)
    {cs cs2 : List PA} (hv : (pathR fi24_checks).Valid cs) (hv2 : (pathR fi24_checks).Valid cs2)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw1 ++ rw1 ++ invW cw1).reverse cb[j]!))
    (hb2 : ∀ j < 6, (pathR fi24_checks).ev cs2 j = piF (evS (cw2 ++ rw2 ++ invW cw2).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ))
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (hsub : (cfgF fi24_checks ord FXs [] frc cs cs2).sub 6 0 [] = 0) :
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
  have S := setupF fi24_checks ord FXs [] frc hv hv2 (fwd_frc fi24_checks g1 hv frc hbase1 hfrc)
    (by intro fp hfp; simp at hfp)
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

/-- one level-0 candidate of the empty transporter search -/
@[expose] def okP (c : Cfg 306936 6 (List PA)) (t : List PA) : Bool :=
  !c.condK 0 c.E.idC t || Nat.beq (c.sub 5 1 (c.E.mc c.E.idC t)) 0

theorem sub_six_zero (c : Cfg 306936 6 (List PA))
    (h : ∀ t ∈ c.Ts 0 c.E.idC, okP c t = true) : c.sub 6 0 c.E.idC = 0 := by
  show ((c.Ts 0 c.E.idC).map fun t =>
    if c.condK 0 c.E.idC t then c.sub 5 1 (c.E.mc c.E.idC t) else 0).sum = 0
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
  have := h t ht
  unfold okP at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h1 | h1
  · simp [h1]
  · simp only [Nat.beq_eq] at h1
    simp [h1]

end CFSG.LeanEval.Ore.Fi24S
