module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkSurv

/-!
# Fi24' bulk evaluation, (a)(3): soundness of the survivor bitset

Every candidate `[(false, i, k)]` of the identity prefix that passes `condK` lies in
`relabelBits (survBits W hbs ord i)`.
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

theorem iter_lt {W : List ℕ} (hr : ∀ l ∈ W, l < 26) (e : ℕ) {x : ℕ} (hx : x < 306936) :
    (evW W)^[e] x < 306936 := by
  induction e with
  | zero => exact hx
  | succ e ih => rw [Function.iterate_succ_apply']; exact (apWord_ev W hr _ ih).2

theorem lab_iter_l {F : ℕ → ℕ} {W : List ℕ} (hr : ∀ l ∈ W, l < 26)
    (hF : ∀ z < 306936, F z = piF (evW W (piF z))) (e : ℕ) {p q : ℕ} (hp : p < 306936)
    (hq : q < 306936) :
    fi24T.labC (F^[e] p) q = labS ((evW W)^[e] (piF p)) (piF q) := by
  obtain ⟨h1, h2⟩ := iterF hr hF e p hp
  rw [h1, labC_piF (piF_lt h2) hq, piF_invol]

theorem iter_cA {W : List ℕ} {hbs : List (List ℕ)} (hr : ∀ l ∈ W, l < 26) (e i j : ℕ)
    (hi : (hbs.getD i []) = hbs.getD i [] ∧ evW (hbs.getD i []) 0 < 306936)
    (hj : evW (hbs.getD j []) 0 < 306936) :
    cA W hbs e i j = labS ((evW W)^[e] (evW (hbs.getD i []) 0)) (evW (hbs.getD j []) 0) := by
  unfold cA
  rw [evW_append, evW_pw]
  have h1 := iter_lt hr e hi.2
  rw [labC_piF (piF_lt h1) (piF_lt hj), piF_invol, piF_invol]

theorem iter_cB {W : List ℕ} {hbs : List (List ℕ)} (hr : ∀ l ∈ W, l < 26) (e i j : ℕ)
    (hi : evW (hbs.getD i []) 0 < 306936) (hj : evW (hbs.getD j []) 0 < 306936) :
    cB W hbs e i j = labS ((evW W)^[e] (evW (hbs.getD j []) 0)) (evW (hbs.getD i []) 0) := by
  unfold cB
  rw [evW_append, evW_pw]
  have h1 := iter_lt hr e hj
  rw [labC_piF (piF_lt h1) (piF_lt hi), piF_invol, piF_invol]

theorem survBitsN_sound {W : List ℕ} {hbs hYL : List (List ℕ)} {ord i k Mask : ℕ}
    {frc : ℕ → Option (ℕ × ℕ)} {cs x : List PA} (hi : i < 6) (hr : ∀ l ∈ W, l < 26)
    (hF : ∀ z < 306936, (Fi24Tables.pathR fi24_checks).ev cs z = piF (evW W (piF z)))
    (hxv : (Fi24Tables.pathR fi24_checks).Valid x)
    (hhb : ∀ j ≤ i, (∀ l ∈ hbs.getD j [], l < 26) ∧ evW (hbs.getD j []) 0 = cb[j]!)
    (hY : ∀ j < i, (∀ l ∈ hYL.getD j [], l < 26) ∧
      evW (hYL.getD j []) 0 = piF ((Fi24Tables.pathR fi24_checks).ev x j))
    (hk : k < (Fi24Tables.pathR fi24_checks).cnt i)
    (h : (cfgC ord 0 [] frc cs).condK i x [(false, i, k)] = true)
    (hmask : Mask.testBit (piF ((Fi24Tables.pathR fi24_checks).ev x
      ((Fi24Tables.pathR fi24_checks).tev i k i))) = true) :
    (relabelBits (survBitsN W hbs hYL ord i Mask)).testBit
      ((Fi24Tables.pathR fi24_checks).ev x ((Fi24Tables.pathR fi24_checks).tev i k i)) = true := by
  have hz : (Fi24Tables.pathR fi24_checks).tev i k i < 306936 := by
    rw [(Fi24Tables.pathR fi24_checks).tev_eq i hi k hk i (by omega)]
    exact app_lt _ (by omega)
  have hEv : ∀ p < 306936, (Fi24Tables.pathR fi24_checks).ev x p < 306936 := by
    intro p hp
    rw [(Fi24Tables.pathR fi24_checks).ev_eq x hxv p hp]
    exact app_lt _ hp
  have hA := node_specN (cs := cs) (x := x) hi hk h
  have hw : (Fi24Tables.pathR fi24_checks).ev x ((Fi24Tables.pathR fi24_checks).tev i k i) < 306936 :=
    hEv _ hz
  generalize (Fi24Tables.pathR fi24_checks).ev x ((Fi24Tables.pathR fi24_checks).tev i k i) = w at hw hA hmask ⊢
  rw [testBit_relabelBits_piF]
  unfold survBitsN
  rw [testBit_foldl_land, hmask, Bool.true_and, List.all_eq_true]
  have hu : piF w < 306936 := piF_lt hw
  intro r hr'
  unfold rowsL at hr'
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr'
  obtain ⟨e, he, j, hj, hr''⟩ := hr'
  obtain ⟨hAe, hBe⟩ := hA e he j hj
  have hbi := hhb i le_rfl
  have hbj := hhb j (by omega)
  have hYj := hY j hj
  have hcbi : cb[i]! < 306936 := cb_lt i hi
  have hcbj : cb[j]! < 306936 := cb_lt j (by omega)
  have hi6 : i < 306936 := by omega
  have hj6 : j < 306936 := by omega
  have hYlt : (Fi24Tables.pathR fi24_checks).ev x j < 306936 := hEv j hj6
  have hpi := piF_base i hi
  have hpj := piF_base j (by omega)
  rw [lab_iter_l hr hF e hi6 hj6, lab_iter_l hr hF e hw hYlt, hpi, hpj] at hAe
  rw [lab_iter_l hr hF e hj6 hi6, lab_iter_l hr hF e hYlt hw, hpj, hpi] at hBe
  have hev_i : evW (hbs.getD i []) 0 = cb[i]! := hbi.2
  have hev_j : evW (hbs.getD j []) 0 = cb[j]! := hbj.2
  have hYc : piF ((Fi24Tables.pathR fi24_checks).ev x j) < 306936 := piF_lt hYlt
  rcases hr'' with rfl | rfl
  · -- rowA
    unfold rowA
    have hRlt : labRowBits (hYL.getD j []) (cA W hbs e i j) < 2 ^ 306936 :=
      gatherW_lt (lab0Bits_lt _)
    rw [gatherW_bit (pw_lt26 hr e) hRlt hu, labRowBits_bit _ hYj.1 _
      ((apWord_ev _ (pw_lt26 hr e) _ hu).2), evW_pw, hYj.2,
      iter_cA hr e i j ⟨rfl, by rw [hev_i]; exact hcbi⟩ (by rw [hev_j]; exact hcbj), hev_i, hev_j]
    simpa using hAe.symm
  · -- rowB
    unfold rowB
    have hl26 : ∀ l ∈ pw W e ++ hYL.getD j [], l < 26 := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact pw_lt26 hr e l hl
      · exact hYj.1 l hl
    rw [labRowBits_bit _ hl26 _ hu, evW_append, evW_pw, hYj.2,
      iter_cB hr e i j (by rw [hev_i]; exact hcbi) (by rw [hev_j]; exact hcbj), hev_i, hev_j,
      labS_comm]
    simpa using hBe.symm

end CFSG.LeanEval.Ore.Fi24S
