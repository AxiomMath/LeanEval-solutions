module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkSound
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

/-!
# Fi24' bulk evaluation, (a)(4): hypotheses in the usual form, and the identity-prefix instance

`hF_of_hb`: from the base-point agreement `hb` used by `cent_plain` (and a valid path code `cs`) the action of
`cs` on all points is `piF ∘ evW W ∘ piF`.  `survBits_sound` is `survBitsN_sound` at `x = []`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem hF_of_hb {W : List ℕ} {cs : List PA} (hr : ∀ l ∈ W, l < 26)
    (hv : (Fi24Tables.pathR fi24_checks).Valid cs)
    (hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev cs j = piF (evS W.reverse cb[j]!)) :
    ∀ z < 306936, (Fi24Tables.pathR fi24_checks).ev cs z = piF (evW W (piF z)) := by
  have hbase : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev cs j =
      app fi24T.π (idx 306936 (wordElt W) (app fi24T.π⁻¹ j)) := by
    intro j hj
    have hpi : app fi24T.π⁻¹ j = cb[j]! := by
      have := fi24T.hπ j hj
      have h2 := congrArg (app fi24T.π⁻¹) this
      rw [app_inv_app] at h2
      rw [← h2]; exact chainBase_eq j hj
    have hlt : cb[j]! < 306936 := cb_lt j hj
    rw [hpi, idx_wordElt_ev _ hr _ hlt, ← evS_reverse _ hr _ hlt]
    have hlt2 : evS W.reverse cb[j]! < 306936 := by
      rw [evS_reverse _ hr _ hlt]; exact (apWord_ev _ hr _ hlt).2
    rw [hb j hj, piF_eq]
    exact (app_piP hlt2).symm
  have hτ := Fi24Tables.perm_eq_img fi24_checks (wordElt W) hv hbase
  intro z hz
  rw [(Fi24Tables.pathR fi24_checks).ev_eq cs hv z hz, hτ, Fi24Tables.app_img fi24T _ hz]
  have e : app fi24T.π⁻¹ z = piF z := by
    show app piP⁻¹ z = piF z
    rw [piP_inv, app_piP hz, piF_eq]
  rw [e, idx_wordElt_ev _ hr _ (piF_lt hz)]
  have hlt : evW W (piF z) < 306936 := (apWord_ev _ hr _ (piF_lt hz)).2
  show app piP _ = _
  rw [app_piP hlt]
  simp only [piF_eq]

/-- identity-prefix soundness: every `condK`-passing candidate of level `i` is a survivor -/
theorem survBits_sound {W : List ℕ} {hbs : List (List ℕ)} {ord i k : ℕ}
    {frc : ℕ → Option (ℕ × ℕ)} {cs : List PA} (hi : i < 6) (hr : ∀ l ∈ W, l < 26)
    (hF : ∀ z < 306936, (Fi24Tables.pathR fi24_checks).ev cs z = piF (evW W (piF z)))
    (hhb : ∀ j ≤ i, (∀ l ∈ hbs.getD j [], l < 26) ∧ evW (hbs.getD j []) 0 = cb[j]!)
    (hk : k < (Fi24Tables.pathR fi24_checks).cnt i)
    (h : (cfgC ord 0 [] frc cs).condK i [] [(false, i, k)] = true) :
    (relabelBits (survBits W hbs ord i)).testBit ((Fi24Tables.pathR fi24_checks).tev i k i) = true := by
  have hz : (Fi24Tables.pathR fi24_checks).tev i k i < 306936 := by
    rw [(Fi24Tables.pathR fi24_checks).tev_eq i hi k hk i (by omega)]
    exact app_lt _ (by omega)
  have hev : ∀ p, (Fi24Tables.pathR fi24_checks).ev [] p = p := fun p => rfl
  have := survBitsN_sound (Mask := 2 ^ 306936 - 1) (x := []) (hYL := hbs) hi hr hF
    (fun a ha => absurd ha (by simp)) hhb
    (fun j hj => by
      refine ⟨(hhb j hj.le).1, ?_⟩
      rw [hev, piF_base j (by omega)]; exact (hhb j hj.le).2) hk h
    (by rw [hev, Nat.testBit_two_pow_sub_one]; simp [piF_lt hz])
  rw [hev] at this
  exact this

end CFSG.LeanEval.Ore.Fi24S
