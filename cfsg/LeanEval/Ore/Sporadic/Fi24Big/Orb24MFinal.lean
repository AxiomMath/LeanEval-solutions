module

public import LeanEval.Ore.Sporadic.Fi24Big.Orb24M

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
/-- **Centraliser bound**, plain search (no power trick). -/
theorem cent_plain_orbM (rw cw : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hcw : ∀ l ∈ cw, l < 26)
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw ++ rw ++ invW cw).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (R : ℕ → List ℕ) (Ys : ℕ → List (List PA)) (MV : ℕ → ℕ) (rk ptr jj : ℕ → ℕ → ℕ)
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY cs y i = true)
    (hMV : ∀ i < 6, ∀ v, (MV i).testBit v = true → v < 306936)
    (hstep : ∀ i < 6, ∀ v < 306936, (MV i).testBit v = true → (rk i v = 0 ∧ v ∈ R i) ∨
      (0 < rk i v ∧ jj i v < (Ys i).length ∧ (MV i).testBit (ptr i v) = true ∧
        rk i (ptr i v) < rk i v ∧
        (pathR fi24_checks).ev ((Ys i).getD (jj i v) []) v = ptr i v))
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOK (cfgC ord FXs [] frc cs) i r)
    (hA : ∀ i < 6, ∀ t ∈ (cfgC ord FXs [] frc cs).Ts i (cfgC ord FXs [] frc cs).E.idC,
      (cfgC ord FXs [] frc cs).E.dg t i ∈ A i ∨
      (cfgC ord FXs [] frc cs).condK i (cfgC ord FXs [] frc cs).E.idC t = false ∨
      (cfgC ord FXs [] frc cs).sub (6 - 1 - i) (i + 1) t = 0 ∨
      (MV i).testBit ((cfgC ord FXs [] frc cs).E.dg t i) = true) :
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
  have key := fi24_cent_of_dataC_orbM (c0 * g0 * c0⁻¹) hv hbase ord FXs frc A hfrc R Ys MV rk ptr jj hY hMV hstep hR hA
  exact le_trans (card_centralizer_conj_le c0 g0) key

end CFSG.LeanEval.Ore.Fi24S
