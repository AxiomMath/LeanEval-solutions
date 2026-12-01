module

public import LeanEval.Ore.Sporadic.HNC2A.ClassMain

/-!
# HN, the block `C(2A)`: final statements for the words of the classes `8a, 10a, 22a, 40a, 40b`
-/

public section

set_option maxRecDepth 1000000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier
open CFSG.LeanEval.Ore.CertKitFast.HNC2A.Q (data)

theorem z0_sq : z0 * z0 = 1 := by
  have := eqB_sound (u := zW ++ zW) (v := []) (fun l hl => by
      rcases List.mem_append.1 hl with h | h <;> exact kExp_lt zk l h) (fun l hl => by simp at hl)
    eq_zsq
  exact Subtype.ext (by
    show wordPerm zW * wordPerm zW = 1
    rw [← wordPerm_append]; exact this)

theorem c2a_final (h2a : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000) :
    Subgroup.centralizer ({z0} : Set PH) = Kp ∧ 177408000 ≤ Nat.card Kp ∧
    Nat.card (Subgroup.centralizer ({wordPH (kExp cand8a)} : Set PH)) ≤ 80 ∧
    Nat.card (Subgroup.centralizer ({wordPH (kExp cand10a)} : Set PH)) ≤ 2000 ∧
    Nat.card (Subgroup.centralizer ({wordPH (kExp cand22a)} : Set PH)) ≤ 22 ∧
    Nat.card (Subgroup.centralizer ({wordPH (kExp cand40a)} : Set PH)) ≤ 40 ∧
    Nat.card (Subgroup.centralizer ({wordPH (kExp cand40b)} : Set PH)) ≤ 40 ∧
    Nat.card (Subgroup.centralizer ({(⟨wordPH (kExp xkW), kExp_mem xkW⟩ : Kp)} : Set Kp)) ≤ 2000 ∧
    ¬ IsConj (wordPH (kExp cand40a)) (wordPH (kExp cand40b)) := by
  obtain ⟨Q, _, _, ψ, τ, hx, h1, h2, h3⟩ := c2a_core h2a
  have gen : ∀ (k : Fin data.K) (m c : ℕ),
      (wordPH (kExp (qC.getD k []))) ^ m = z0 → [80, 1000, 11, 20, 20, 1000].getD k 0 ≤ c →
      Nat.card (Subgroup.centralizer ({wordPH (kExp (qC.getD k []))} : Set PH)) ≤ 2 * c :=
    fun k m c hm hc => hx.class_bound ⟨wordPH (kExp (qC.getD k [])), kExp_mem _⟩ m hm _
      (by rw [h1 k]; exact le_trans (h3 k) hc)
  refine ⟨hx.cent_eq, hx.Kp_ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 8a
    let g : Kp := ⟨wordPH (kExp cand8a), kExp_mem _⟩
    let u : PH := wordPH (kExp yW)
    let y : Kp := ⟨u⁻¹, Subgroup.inv_mem _ (kExp_mem yW)⟩
    have e := eqB_sound (u := kExp cand8a ++ kExp yW) (v := kExp yW ++ kExp cand8a ++ zW)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h <;> exact kExp_lt _ l h)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · rcases List.mem_append.1 h with h | h <;> exact kExp_lt _ l h
        · exact kExp_lt zk l h) eq_W1
    have e' : wordPH (kExp cand8a) * u = u * wordPH (kExp cand8a) * z0 := Subtype.ext (by
      show wordPerm (kExp cand8a) * wordPerm (kExp yW) =
        wordPerm (kExp yW) * wordPerm (kExp cand8a) * wordPerm zW
      rw [← wordPerm_append, ← wordPerm_append, ← wordPerm_append]
      simpa using e)
    have hy : y * g * y⁻¹ = g * ⟨z0, hx.hz⟩ := Subtype.ext (by
      show u⁻¹ * wordPH (kExp cand8a) * u⁻¹⁻¹ = wordPH (kExp cand8a) * z0
      rw [inv_inv]
      calc u⁻¹ * wordPH (kExp cand8a) * u = u⁻¹ * (wordPH (kExp cand8a) * u) := by group
        _ = _ := by rw [e']; group)
    exact hx.class_bound' g y 4 (wordPH_kExp_rep cand8a 4).symm hy 80
      (by
        have h5 := h3 ⟨0, by decide +kernel⟩
        rw [← h1 ⟨0, by decide +kernel⟩] at h5
        exact h5)
  · exact gen ⟨1, by decide +kernel⟩ 5 1000 (pow_eq_z0 cand10a 5 eq_p10) (by decide +kernel)
  · exact gen ⟨2, by decide +kernel⟩ 11 11 (pow_eq_z0 cand22a 11 eq_p22) (by decide +kernel)
  · exact gen ⟨3, by decide +kernel⟩ 20 20 (pow_eq_z0 cand40a 20 eq_p40a) (by decide +kernel)
  · exact gen ⟨4, by decide +kernel⟩ 20 20 (pow_eq_z0 cand40b 20 eq_p40b) (by decide +kernel)
  · have hA := hx.card_cent_le ⟨wordPH (kExp xkW), kExp_mem xkW⟩
    rw [show ψ ⟨wordPH (kExp xkW), kExp_mem xkW⟩ = τ ⟨5, by decide +kernel⟩ from
      h1 ⟨5, by decide +kernel⟩] at hA
    have h5 : Nat.card (Subgroup.centralizer ({τ ⟨5, by decide +kernel⟩} : Set Q)) ≤ 1000 :=
      h3 ⟨5, by decide +kernel⟩
    omega
  · -- the twins
    let ga : Kp := ⟨wordPH (kExp cand40a), kExp_mem _⟩
    let gb : Kp := ⟨wordPH (kExp cand40b), kExp_mem _⟩
    let w : Kp := ⟨wordPH (kExp wW), kExp_mem _⟩
    have hka : (ga : PH) ^ 20 = z0 := pow_eq_z0 cand40a 20 eq_p40a
    have hkb : (gb : PH) ^ 20 = z0 := pow_eq_z0 cand40b 20 eq_p40b
    have e := eqB_sound (u := kExp (rep cand40a 21) ++ kExp wW) (v := kExp wW ++ kExp cand40b)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h <;> exact kExp_lt _ l h)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h <;> exact kExp_lt _ l h) eq_W2
    have hw : (ga : PH) ^ (20 + 1) * w = w * gb := by
      have := wordPH_kExp_rep cand40a 21
      refine Subtype.ext ?_
      show (wordPH (kExp cand40a) ^ (20 + 1) : PH).1 * wordPerm (kExp wW) = wordPerm (kExp wW) * wordPerm (kExp cand40b)
      rw [← this]
      show wordPerm (kExp (rep cand40a 21)) * wordPerm (kExp wW) = _
      rw [← wordPerm_append, ← wordPerm_append]; exact e
    -- the order of `ga`
    have h8 : (ga : PH) ^ 8 ≠ 1 := by
      rw [← wordPH_kExp_rep]
      intro h
      exact neB_sound (kExp_lt _) ne_a8 (congrArg Subtype.val h)
    have hne : z0 ≠ 1 := hx.hz1
    have hdvd : orderOf (ga : PH) ∣ 40 := by
      apply orderOf_dvd_of_pow_eq_one
      calc (ga : PH) ^ 40 = ((ga : PH) ^ 20) * ((ga : PH) ^ 20) := by rw [← pow_add]
        _ = 1 := by rw [hka]; exact z0_sq
    have hn20 : ¬ orderOf (ga : PH) ∣ 20 := fun h => hne (hka ▸ orderOf_dvd_iff_pow_eq_one.1 h)
    have hn8 : ¬ orderOf (ga : PH) ∣ 8 := fun h => h8 (orderOf_dvd_iff_pow_eq_one.1 h)
    have hord : orderOf (ga : PH) = 40 := by
      have key : ∀ d ≤ 40, d ∣ 40 → ¬ d ∣ 20 → ¬ d ∣ 8 → d = 40 := by decide
      exact key _ (Nat.le_of_dvd (by norm_num) hdvd) hdvd hn20 hn8
    have hordK : orderOf ga = 40 := (Subgroup.orderOf_coe ga).symm.trans hord
    have hP : Nat.card (pre ψ ga) ≤ Nat.card (Subgroup.centralizer ({ga} : Set Kp)) := by
      have hpre := hx.card_pre ga
      rw [show ψ ga = τ ⟨3, by decide +kernel⟩ from h1 ⟨3, by decide +kernel⟩] at hpre
      have h5 : Nat.card (Subgroup.centralizer ({τ ⟨3, by decide +kernel⟩} : Set Q)) ≤ 20 :=
        h3 ⟨3, by decide +kernel⟩
      have hzp : Nat.card (Subgroup.zpowers ga) ≤ Nat.card (Subgroup.centralizer ({ga} : Set Kp)) :=
        Subgroup.card_le_of_le (by
          rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
          intro a ha; rw [Set.mem_singleton_iff] at ha; rw [ha])
      rw [Nat.card_zpowers, hordK] at hzp
      omega
    exact hx.not_conj_twin ga gb 20 hka hkb hP w hw

end CFSG.LeanEval.Ore.HNC2A
