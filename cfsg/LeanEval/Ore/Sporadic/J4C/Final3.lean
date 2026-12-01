module

public import LeanEval.Ore.Sporadic.J4C.Pairs
public import LeanEval.Ore.Sporadic.J4C.Lift

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.J4

/-! ### checks on the data -/

@[expose] def cenOK (kk : Nat) : Bool := CENL.getD kk 0 != 1 || cenChk (clsT kk)

/-- the non-DFS pair methods -/
@[expose] def pairOK (e : Nat × Nat × Nat × Nat) : Bool :=
  if e.2.2.1 = 0 then clsO e.1 != clsO e.2.1
  else if e.2.2.1 = 1 then fixCnt (clsT e.1) e.2.2.2 != fixCnt (clsT e.2.1) e.2.2.2
  else if e.2.2.1 = 2 then
    (CENL.getD e.1 0 == 1 || CENL.getD e.2.1 0 == 1) &&
      (List.range 3).any (fun p => ap11 (clsT e.1) p != ap11 (clsT e.2.1) p)
  else decide (e.2.2.1 = 3)

/-- every pair `1 ≤ j < k < 65` has a method entry -/
@[expose] def pairCov : Bool :=
  (List.range 65).all fun j => (List.range 65).all fun k =>
    j < 1 || k ≤ j || PMETH.any (fun e => e.1 == j && e.2.1 == k)

/-- the number of centralisers' bound -/
@[expose] def Nk (kk : Nat) : Nat :=
  if CENL.getD kk 0 == 1 then 2661120 else Nprod (clsA kk) 0 3

theorem clsChk_base {kk : Nat} (h : clsChk kk = true) : baseChk kk = true := by
  simp only [clsChk, Bool.and_eq_true] at h
  exact h.1

/-- commutator witnesses give `J`-commutators (non-special classes) -/
theorem hJ_of_comm {kk : Nat} (h : clsChk kk = true) (h4 : kk ≠ 4) (h5 : kk ≠ 5) :
    ∃ γ : Gam, rho γ = tauC kk ∧ (γ : J) ∈ commutatorSet J := by
  have hb := clsChk_base h
  have hc : commChk kk = true := by
    simp only [clsChk, Bool.and_eq_true, h4, h5, if_false] at h
    exact h.2
  simp only [commChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hx, hy⟩, hj⟩ := hc
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = XSL.getD kk (0, 0, 0) := ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ : ∃ ys, ys = YSL.getD kk (0, 0, 0) := ⟨_, rfl⟩
  rw [← hxs] at hx hj
  rw [← hys] at hy hj
  have hxG : nfPerm xs ∈ Gp := nfPerm_mem hx
  have hyG : nfPerm ys ∈ Gp := nfPerm_mem hy
  have hcomm : nfPerm xs * nfPerm ys * (nfPerm xs)⁻¹ * (nfPerm ys)⁻¹ = tauC kk := by
    refine perm_eq_of_base (Gp.mul_mem (Gp.mul_mem (Gp.mul_mem hxG hyG) (Gp.inv_mem hxG))
      (Gp.inv_mem hyG)) (tauC_mem hb) (fun j hj3 => ?_)
    rw [List.all_eq_true] at hj
    have h1 := hj j (List.mem_range.2 hj3)
    simp only [beq_iff_eq] at h1
    have hlt : j < 1980 := by omega
    have q1 : app (nfPerm ys)⁻¹ j = nfEvI ys j := app_nfPerm_inv hy hlt
    have q2 : app (nfPerm xs)⁻¹ (app (nfPerm ys)⁻¹ j) = nfEvI xs (nfEvI ys j) := by
      rw [app_nfPerm_inv hx (app_lt _ hlt), q1]
    have q3 : app (nfPerm ys) (app (nfPerm xs)⁻¹ (app (nfPerm ys)⁻¹ j)) =
        nfEv ys (nfEvI xs (nfEvI ys j)) := by
      rw [app_nfPerm hy (app_lt _ (app_lt _ hlt)), q2]
    have q4 : app (nfPerm xs) (app (nfPerm ys) (app (nfPerm xs)⁻¹ (app (nfPerm ys)⁻¹ j))) =
        nfEv xs (nfEv ys (nfEvI xs (nfEvI ys j))) := by
      rw [app_nfPerm hx (app_lt _ (app_lt _ (app_lt _ hlt))), q3]
    rw [app_mul, app_mul, app_mul, q4, h1, clsT_app hb j hlt]
  obtain ⟨γx, hγx⟩ := MonoidHom.mem_range.1 hxG
  obtain ⟨γy, hγy⟩ := MonoidHom.mem_range.1 hyG
  refine ⟨γx * γy * γx⁻¹ * γy⁻¹, ?_, ⟨γx, γy, ?_⟩⟩
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, hγx, hγy]; exact hcomm
  · simp [commutatorElement_def]

theorem hA_of_chk {kk i : Nat} (h : centChk kk i 0 (cntN i) = true) :
    ∀ t ∈ (cfgC kk).Ts i (cfgC kk).E.idC, (cfgC kk).E.dg t i ∈ clsA kk i ∨
      (cfgC kk).condK i (cfgC kk).E.idC t = false ∨ (cfgC kk).sub (3 - 1 - i) (i + 1) t = 0 := by
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  have := (centChk_iff.1 h) j (Nat.zero_le _) (List.mem_range.1 hj)
  simp only [centP, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at this
  rcases this with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem cent_bound {kk : Nat} (hb : baseChk kk = true) (h0 : centChk kk 0 0 1980 = true)
    (h1 : centChk kk 1 0 336 = true) (h2 : centChk kk 2 0 4 = true) :
    Nat.card (Subgroup.centralizer ({(⟨tauC kk, tauC_mem hb⟩ : Gp)} : Set Gp)) ≤ Nprod (clsA kk) 0 3 := by
  obtain ⟨c0, c1, c2⟩ := cnt_vals
  refine cent_card_le (tauC_mem hb) (c := cfgC kk)
    (setup_of lab_inv_Gp (tauC_mem hb) (tauC_mem hb) (clsT_app hb) (clsT_app hb)) (clsA kk) ?_
  intro i hi t ht
  interval_cases i
  · exact hA_of_chk (by rw [c0]; exact h0) t ht
  · exact hA_of_chk (by rw [c1]; exact h1) t ht
  · exact hA_of_chk (by rw [c2]; exact h2) t ht

theorem no_tr_pair {j k : Nat} (hj : baseChk j = true) (hk : baseChk k = true)
    (h : pairChk j k = true) : ¬ ∃ y ∈ Gp, y * tauC j = tauC k * y := by
  have S := setup_of (ord := clsO j) lab_inv_Gp (tauC_mem hj) (tauC_mem hk) (clsT_app hj) (clsT_app hk)
  refine no_transporter (c := cfgP j k) S ?_
  simpa [pairChk] using h

theorem no_tr_central {j k : Nat} (hj : baseChk j = true) (hk : baseChk k = true)
    (hcj : cenChk (clsT j) = true) (hne : ∃ p < 3, ap11 (clsT j) p ≠ ap11 (clsT k) p) :
    ¬ ∃ y ∈ Gp, y * tauC j = tauC k * y := by
  rintro ⟨y, hy, hyc⟩
  have hcen := central_of_gens (clsT_app hj) hcj y hy
  have : tauC k = tauC j := mul_right_cancel (hyc.symm.trans hcen)
  obtain ⟨p, hp, hne⟩ := hne
  apply hne
  rw [clsT_app hj p (by omega), clsT_app hk p (by omega), this]

theorem no_tr_central' {j k : Nat} (hj : baseChk j = true) (hk : baseChk k = true)
    (hck : cenChk (clsT k) = true) (hne : ∃ p < 3, ap11 (clsT j) p ≠ ap11 (clsT k) p) :
    ¬ ∃ y ∈ Gp, y * tauC j = tauC k * y := by
  rintro ⟨y, hy, hyc⟩
  have hcen := central_of_gens (clsT_app hk) hck y hy
  have : tauC j = tauC k := mul_left_cancel (hyc.trans hcen.symm)
  obtain ⟨p, hp, hne⟩ := hne
  apply hne
  rw [clsT_app hj p (by omega), clsT_app hk p (by omega), this]

theorem pairCov_spec (h : pairCov = true) {j k : Nat} (hj : 1 ≤ j) (hjk : j < k) (hk : k < 65) :
    ∃ e ∈ PMETH, e.1 = j ∧ e.2.1 = k := by
  rw [pairCov, List.all_eq_true] at h
  have h1 := h j (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (h3 | h3) | ⟨e, he, h4, h5⟩
  · omega
  · omega
  · exact ⟨e, he, h4, h5⟩

theorem c_cE_cover_of
    (hcls : ∀ k < 64, clsChk (k + 1) = true)
    (hcen : ∀ k < 64, cenOK (k + 1) = true)
    (hcent : ∀ k < 64, CENL.getD (k + 1) 0 = 1 ∨
      (centChk (k + 1) 0 0 1980 = true ∧ centChk (k + 1) 1 0 336 = true ∧
        centChk (k + 1) 2 0 4 = true))
    (hpm : ∀ e ∈ PMETH, pairOK e = true)
    (hcov : pairCov = true)
    (hdfs : ∀ e ∈ PMETH, e.2.2.1 = 3 → pairChk e.1 e.2.1 = true)
    (hsum : 2661120 ≤ 1 + ∑ k : Fin 64, 2661120 / Nk (k.val + 1))
    (hsp4 : ∃ γ : Gam, rho γ = tauC 4 ∧ (γ : J) ∈ commutatorSet J)
    (hsp5 : ∃ γ : Gam, rho γ = tauC 5 ∧ (γ : J) ∈ commutatorSet J) :
    ∀ g ∈ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J), g ∈ commutatorSet J := by
  classical
  haveI : Fintype Gp := Fintype.ofFinite _
  have hb : ∀ k : Fin 64, baseChk (k.val + 1) = true := fun k => clsChk_base (hcls k.val k.2)
  let τ : Fin 64 → Perm (Fin 1980) := fun k => tauC (k.val + 1)
  have hτG : ∀ k, τ k ∈ Gp := fun k => tauC_mem (hb k)
  let gg : Fin 64 → Gp := fun k => ⟨τ k, hτG k⟩
  have hne : ∀ k, gg k ≠ 1 := fun k h => tauC_ne (hb k) (congrArg Subtype.val h)
  have hcentB : ∀ k, Nat.card (Subgroup.centralizer ({gg k} : Set Gp)) ≤ Nk (k.val + 1) := by
    intro k
    by_cases hc : CENL.getD (k.val + 1) 0 = 1
    · have : Nk (k.val + 1) = 2661120 := by unfold Nk; rw [if_pos (beq_iff_eq.2 hc)]
      rw [this]
      calc _ ≤ Nat.card Gp := Subgroup.card_le_card_group _
        _ = 2661120 := card_Gp
    · have : Nk (k.val + 1) = Nprod (clsA (k.val + 1)) 0 3 := by
        unfold Nk; rw [if_neg (by rw [beq_iff_eq]; exact hc)]
      rw [this]
      rcases hcent k.val k.2 with h | ⟨h0, h1, h2⟩
      · exact absurd h hc
      · exact cent_bound (hb k) h0 h1 h2
  have hnc0 : ∀ j k : Fin 64, j < k → ¬ ∃ y ∈ Gp, y * τ j = τ k * y := by
    intro j k hjk
    obtain ⟨e, he, hej, hek⟩ := pairCov_spec hcov (j := j.val + 1) (k := k.val + 1) (by omega)
      (by have := Fin.lt_def.1 hjk; omega) (by have := k.2; omega)
    have hp := hpm e he
    have hbj := hb j
    have hbk := hb k
    have ej : tauC e.1 = τ j := by rw [hej]
    have ek : tauC e.2.1 = τ k := by rw [hek]
    unfold pairOK at hp
    by_cases m0 : e.2.2.1 = 0
    · rw [if_pos m0] at hp
      simp only [bne_iff_ne, ne_eq] at hp
      refine no_transporter_of_order_ne ?_ Gp
      show orderOf (tauC (j.val + 1)) ≠ orderOf (tauC (k.val + 1))
      rw [tauC_order hbj, tauC_order hbk]
      rw [hej, hek] at hp
      exact hp
    by_cases m1 : e.2.2.1 = 1
    · rw [if_neg m0, if_pos m1] at hp
      simp only [bne_iff_ne, ne_eq] at hp
      refine no_transporter_of_fixCard_ne (e := e.2.2.2) ?_
      rw [← fixCnt_eq (clsT_app hbj), ← fixCnt_eq (clsT_app hbk)]
      rw [hej, hek] at hp
      exact hp
    by_cases m2 : e.2.2.1 = 2
    · rw [if_neg m0, if_neg m1, if_pos m2] at hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne,
        ne_eq, List.mem_range, decide_eq_true_eq] at hp
      obtain ⟨hcn, p, hp3, hpne⟩ := hp
      rw [hej, hek] at hcn hpne
      rcases hcn with h1 | h1
      · have := hcen j.val j.2
        simp only [cenOK, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
        rcases this with h | h
        · exact absurd h1 h
        · exact no_tr_central hbj hbk h ⟨p, hp3, hpne⟩
      · have := hcen k.val k.2
        simp only [cenOK, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
        rcases this with h | h
        · exact absurd h1 h
        · exact no_tr_central' hbj hbk h ⟨p, hp3, hpne⟩
    · have m3 : e.2.2.1 = 3 := by
        rw [if_neg m0, if_neg m1, if_neg m2] at hp
        simpa using hp
      have := hdfs e he m3
      rw [hej, hek] at this
      exact no_tr_pair hbj hbk this
  have hnc : ∀ j k, j ≠ k → ¬ IsConj (gg j) (gg k) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj_of_no_transporter (hτG j) (hτG k) (hnc0 j k h)
    · intro hc
      exact not_conj_of_no_transporter (hτG k) (hτG j) (hnc0 k j h) hc.symm
  have hsumF : Fintype.card Gp ≤ 1 + ∑ k : Fin 64, Fintype.card Gp / Nk (k.val + 1) := by
    rw [← Nat.card_eq_fintype_card, card_Gp]
    exact hsum
  have hcov' := class_cover gg (fun k => Nk (k.val + 1)) hne hcentB hnc hsumF
  refine lift_cover τ hτG (fun x => hcov' x) (fun k => ?_)
  by_cases h4 : k.val + 1 = 4
  · simpa [τ, h4] using hsp4
  by_cases h5 : k.val + 1 = 5
  · simpa [τ, h5] using hsp5
  exact hJ_of_comm (hcls k.val k.2) h4 h5

end CFSG.LeanEval.Ore.J4C
