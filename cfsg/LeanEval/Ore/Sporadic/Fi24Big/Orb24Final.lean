module

public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal
public import LeanEval.Ore.Sporadic.Fi24Big.Orb24

/-!
# Fi24' × CertKitBig: orbit-reduced centraliser bound of a class representative `wordElt rw`

`cent_restricted`: from the search data of the conjugate `g' = c · rep · c⁻¹` (`c = wordElt cw`), with
`Fix(g'^m) = F` certified by the exact corpus fixed-point count of `rep^m`, conclude
`|C_J(wordElt rw)| ≤ ∏ |A_i|`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

open Fi24Tables in
theorem cent_restricted_orb (rw cw : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hcw : ∀ l ∈ cw, l < 26)
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw ++ rw ++ invW cw).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ) (m : ℕ) (F : List ℕ)
    (hnd : F.Nodup) {c : ℕ} (hlen : F.length = c)
    (hfix : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.flatten (List.replicate m rw)) c = true)
    (h0m : (fun z => (pathR fi24_checks).ev cs z)^[m] 0 = 0)
    (hFm : ∀ a ∈ F, a < 306936 ∧ (fun z => (pathR fi24_checks).ev cs z)^[m] a = a)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (R : ℕ → List ℕ) (Fo : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hFo : ∀ i < 6, forestGo 306936 (Ys i).length
      (fun j v => (pathR fi24_checks).ev ((Ys i).getD j []) v) (R i) (Fo i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK (cfgH ord FXs [] frc cs F) i r)
    (hA : ∀ i < 6, ∀ t ∈ (cfgH ord FXs [] frc cs F).Ts i (cfgH ord FXs [] frc cs F).E.idC,
      (cfgH ord FXs [] frc cs F).E.dg t i ∈ A i ∨
      (cfgH ord FXs [] frc cs F).condK i (cfgH ord FXs [] frc cs F).E.idC t = false ∨
      (cfgH ord FXs [] frc cs F).sub (6 - 1 - i) (i + 1) t = 0 ∨
      (cfgH ord FXs [] frc cs F).E.dg t i ∈ R i ++ (Fo i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({wordElt rw} : Set J)) ≤ Nprod A 0 6 := by
  set c0 : J := wordElt cw with hc0
  set g0 : J := wordElt rw with hg0
  set g' : J := c0 * g0 * c0⁻¹ with hg'
  have hW : g' = wordElt (cw ++ rw ++ invW cw) := by
    rw [wordElt_append, wordElt_append, wordElt_invW]
  have hWl : ∀ l ∈ cw ++ rw ++ invW cw, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hcw l hl
    · exact hr l hl
    · exact lt26_invW hcw l hl
  have hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 g' (app fi24T.π⁻¹ j)) := by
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
  have hτ := perm_eq_img fi24_checks g' hv hbase
  have hit : ∀ e z, z < 306936 → (fun w => (pathR fi24_checks).ev cs w)^[e] z =
      app ((pathR fi24_checks).perm cs ^ e) z := fun e z hz =>
    iter_ev (D := pathR fi24_checks) (cg2 := cs) ⟨hv, rfl⟩ e z hz
  -- Fix(g'^m) = F
  have hcard : Nat.card {x : Fin 306936 // (g' ^ m) • x = x} = c := by
    have e1 : (c0 * g0 * c0⁻¹) ^ m = c0 * g0 ^ m * c0⁻¹ := conj_pow' c0 g0 m
    rw [hg', e1, card_fix_conj, hg0, ← wordElt_pow]
    exact CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound (by
      intro l hl
      simp only [List.mem_flatten, List.mem_replicate] at hl
      obtain ⟨_, ⟨_, rfl⟩, hl⟩ := hl
      exact hr l hl) hfix
  have himg : ∀ y, app (fi24T.img (g' ^ m)) y = app ((pathR fi24_checks).perm cs ^ m) y := by
    intro y
    rw [img_pow, ← hτ]
  have hF := hF_of_card (g' ^ m) hcard F hnd hlen (fun a ha => by
    obtain ⟨h1, h2⟩ := hFm a ha
    refine ⟨h1, ?_⟩
    rw [himg, ← hit m a h1]; exact h2)
  have key := fi24_cent_of_dataH_orb g' hv hbase ord FXs frc A m F h0m
    (fun y hy hyf => hF y hy (by rw [himg, ← hit m y hy]; exact hyf)) hfrc
    R Fo Ys hY hFo hR hA
  exact le_trans (card_centralizer_conj_le c0 g0) key


open Fi24Tables in
/-- **Centraliser bound**, plain search (no power trick). -/
theorem cent_plain_orb (rw cw : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hcw : ∀ l ∈ cw, l < 26)
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw ++ rw ++ invW cw).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (R : ℕ → List ℕ) (Fo : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hFo : ∀ i < 6, forestGo 306936 (Ys i).length
      (fun j v => (pathR fi24_checks).ev ((Ys i).getD j []) v) (R i) (Fo i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK (cfgC ord FXs [] frc cs) i r)
    (hA : ∀ i < 6, ∀ t ∈ (cfgC ord FXs [] frc cs).Ts i (cfgC ord FXs [] frc cs).E.idC,
      (cfgC ord FXs [] frc cs).E.dg t i ∈ A i ∨
      (cfgC ord FXs [] frc cs).condK i (cfgC ord FXs [] frc cs).E.idC t = false ∨
      (cfgC ord FXs [] frc cs).sub (6 - 1 - i) (i + 1) t = 0 ∨
      (cfgC ord FXs [] frc cs).E.dg t i ∈ R i ++ (Fo i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({wordElt rw} : Set J)) ≤ Nprod A 0 6 := by
  set c0 : J := wordElt cw with hc0
  set g0 : J := wordElt rw with hg0
  have hW : c0 * g0 * c0⁻¹ = wordElt (cw ++ rw ++ invW cw) := by
    rw [hc0, hg0, wordElt_append, wordElt_append, wordElt_invW]
  have hWl : ∀ l ∈ cw ++ rw ++ invW cw, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hcw l hl
    · exact hr l hl
    · exact lt26_invW hcw l hl
  have hbase : ∀ j < 6, (pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 (c0 * g0 * c0⁻¹) (app fi24T.π⁻¹ j)) := by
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
  have key := fi24_cent_of_dataC_orb (c0 * g0 * c0⁻¹) hv hbase ord FXs frc A hfrc R Fo Ys hY hFo hR hA
  exact le_trans (card_centralizer_conj_le c0 g0) key

end CFSG.LeanEval.Ore.Fi24S
