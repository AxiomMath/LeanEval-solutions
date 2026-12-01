module

public import LeanEval.Ore.Sporadic.Fi24Big.Orb24Final
public import LeanEval.Ore.Sporadic.Fi24Big.Orb24N

/-!
# Fi24' × CertKitBig: two-level orbit-reduced centraliser bound of a class representative `wordElt rw`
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
theorem cent_plain_orbN (rw cw : List ℕ) (hr : ∀ l ∈ rw, l < 26) (hcw : ∀ l ∈ cw, l < 26)
    {cs : List PA} (hv : (pathR fi24_checks).Valid cs)
    (hb : ∀ j < 6, (pathR fi24_checks).ev cs j = piF (evS (cw ++ rw ++ invW cw).reverse cb[j]!))
    (ord FXs : ℕ) (frc : ℕ → Option (ℕ × ℕ))
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR fi24_checks).ev cs z)^[e] j = i)
    (hC2 : (Cset (GpR fi24T.π) ((pathR fi24_checks).perm cs) 2).card ≤ 1)
    (A : ℕ → List ℕ) (Dead : ℕ → ℕ → Prop)
    (hdead : ∀ i < 2, ∀ q, Dead i q → ¬ Live (GpR fi24T.π) ((pathR fi24_checks).perm cs) i q)
    (hA : ∀ i < 2, ∀ k < (pathR fi24_checks).cnt i,
      (cfgC ord FXs [] frc cs).condK i (cfgC ord FXs [] frc cs).E.idC [(false, i, k)] = true →
      (pathR fi24_checks).tev i k i ∈ A i ∨ Dead i ((pathR fi24_checks).tev i k i)) :
    Nat.card (Subgroup.centralizer ({wordElt rw} : Set J)) ≤ (A 0).length * (A 1).length := by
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
  have key := fi24_cent_of_dataC_orbN (c0 * g0 * c0⁻¹) hv hbase ord FXs frc hfrc hC2 A Dead hdead hA
  exact le_trans (card_centralizer_conj_le c0 g0) key

end CFSG.LeanEval.Ore.Fi24S
