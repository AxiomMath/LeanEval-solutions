module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.OddData

/-!
# C5B-J: `hO` — an odd normal subgroup of `C_G(w)` lies in `⟨z⟩`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData CFSG.LeanEval.Ore.M.C5B.Inst

variable {G : Type*} [Group G] {D : HeisData G} [Finite G]

namespace JSetup

variable (S : JSetup D)

theorem card_zsub : Nat.card S.zsub = 5 := by
  have hle : Subgroup.zpowers D.z ≤ S.Cs := by rw [Subgroup.zpowers_le]; exact S.z_mem_Cs
  have : Nat.card S.zsub = Nat.card (Subgroup.zpowers D.z) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  rw [this, Nat.card_zpowers, D.orderOf_z]

private theorem card_Gam (hCs : Nat.card S.Cs ≤ 6048000) : Nat.card S.Gam = 1209600 := by
  have h1 : Nat.card S.Cs = Nat.card S.Gam * Nat.card S.zsub :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup S.zsub
  rw [S.card_Cs hCs, S.card_zsub] at h1
  omega

theorem genMat_eq (hMA : S.MA = Inst.MA) (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB)
    (hMBi : S.MBi = Inst.MBi) (gensW : List (List ℕ)) (k : ℕ) :
    S.genMat gensW k = OddData.genMatC gensW k := by
  unfold JSetup.genMat OddData.genMatC; rw [hMA, hMAi, hMB, hMBi]

theorem WitOK_iff (hMA : S.MA = Inst.MA) (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB)
    (hMBi : S.MBi = Inst.MBi) (Y Yinv : List (List ℕ)) (h : List ℕ) (e : ℕ) :
    S.WitOK Y Yinv h e ↔ OddData.WitOKC Y Yinv h e := by
  unfold JSetup.WitOK JSetup.witMc OddData.WitOKC OddData.witMcC; rw [hMA, hMAi, hMB, hMBi]

end JSetup

/-- all concrete checks for one Sylow table -/
structure PTOK (p v : ℕ) (gensW : List (List ℕ)) (rows : List (List (List ℕ) × ℕ × ℕ))
    (wits : List (List ℕ × ℕ × ℕ)) : Prop where
  hn : rows.length = p ^ v
  hidx : ¬ p ∣ 1209600 / p ^ v
  hdiv : p ^ v ∣ 1209600
  h0 : JSetup.mat rows 0 = idM
  hpar : ∀ i < rows.length, 0 < i → (rows.getD i JSetup.rowD).2.1 < i ∧
    (rows.getD i JSetup.rowD).2.2 < 2 * gensW.length ∧
    JSetup.mat rows i = mmul (OddData.genMatC gensW (rows.getD i JSetup.rowD).2.2)
      (JSetup.mat rows (rows.getD i JSetup.rowD).2.1)
  hclos : ∀ i < rows.length, ∀ k < 2 * gensW.length, ∃ i' < rows.length,
    JSetup.mat rows i' = mmul (OddData.genMatC gensW k) (JSetup.mat rows i)
  hwf : ∀ i < rows.length, WFM (JSetup.mat rows i)
  hnodup : (rows.map (·.1)).Nodup
  hwit : ∀ i < rows.length, 0 < i → (wits.getD i JSetup.witD).2.1 < rows.length ∧
    OddData.WitOKC (JSetup.mat rows i) (JSetup.mat rows (wits.getD i JSetup.witD).2.1)
      (wits.getD i JSetup.witD).1 (wits.getD i JSetup.witD).2.2

theorem PTOK.not_dvd {p v : ℕ} [Fact p.Prime] {gensW rows wits} (T : PTOK p v gensW rows wits)
    (S : JSetup D) (hCs : Nat.card S.Cs ≤ 6048000) (hMA : S.MA = Inst.MA)
    (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB) (hMBi : S.MBi = Inst.MBi)
    (K : Subgroup S.Gam) [K.Normal] (hodd : Odd (Nat.card K)) : ¬ p ∣ Nat.card K := by
  refine JSetup.not_dvd_odd_normal hCs (S.card_Gam hCs) gensW rows wits T.hn T.hidx T.hdiv T.h0
    ?_ ?_ T.hwf T.hnodup ?_ K hodd
  · simpa only [S.genMat_eq hMA hMAi hMB hMBi] using T.hpar
  · simpa only [S.genMat_eq hMA hMAi hMB hMBi] using T.hclos
  · intro i hi hpos
    obtain ⟨h1, h2⟩ := T.hwit i hi hpos
    exact ⟨h1, (S.WitOK_iff hMA hMAi hMB hMBi _ _ _ _).2 h2⟩


theorem ptok3 : PTOK 3 3 OddData.gens3 OddData.rows3 OddData.wits3 :=
  ⟨OddData.chk3_len.trans (by norm_num), by norm_num, by norm_num, OddData.chk3_h0,
    OddData.chk3_par, OddData.chk3_clos, OddData.chk3_wf, OddData.chk3_nodup,
    OddData.chk3_wit⟩

theorem ptok5 : PTOK 5 2 OddData.gens5 OddData.rows5 OddData.wits5 :=
  ⟨OddData.chk5_len.trans (by norm_num), by norm_num, by norm_num, OddData.chk5_h0,
    OddData.chk5_par, OddData.chk5_clos, OddData.chk5_wf, OddData.chk5_nodup,
    OddData.chk5_wit⟩

theorem ptok7 : PTOK 7 1 OddData.gens7 OddData.rows7 OddData.wits7 :=
  ⟨OddData.chk7_len.trans (by norm_num), by norm_num, by norm_num, OddData.chk7_h0,
    OddData.chk7_par, OddData.chk7_clos, OddData.chk7_wf, OddData.chk7_nodup,
    OddData.chk7_wit⟩

/-- **hO**: an odd normal subgroup of `C_G(w)` is contained in `⟨z⟩` -/
theorem hO_zpowers (S : JSetup D) (hCs : Nat.card S.Cs ≤ 6048000) (hMA : S.MA = Inst.MA)
    (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB) (hMBi : S.MBi = Inst.MBi)
    (K : Subgroup G) (hKle : K ≤ S.Cs) (hKn : ∀ c ∈ S.Cs, ∀ k ∈ K, c * k * c⁻¹ ∈ K)
    (hodd : Odd (Nat.card K)) : ∀ k ∈ K, k ∈ Subgroup.zpowers D.z := by
  let f : S.Cs →* S.Gam := QuotientGroup.mk' S.zsub
  let K' : Subgroup S.Cs := K.subgroupOf S.Cs
  let Kb : Subgroup S.Gam := K'.map f
  haveI hKbn : Kb.Normal := ⟨fun n hn g => by
    obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hn
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective g
    refine Subgroup.mem_map.2 ⟨c * k' * c⁻¹, ?_, by simp [f]⟩
    rw [Subgroup.mem_subgroupOf] at hk' ⊢
    simpa using hKn c c.2 k' hk'⟩
  have hKcard : Nat.card K' = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKle).toEquiv
  have hodd' : Odd (Nat.card Kb) := by
    have hd : Nat.card Kb ∣ Nat.card K' :=
      Subgroup.card_dvd_of_surjective (MonoidHom.subgroupMap_surjective f K')
    rw [hKcard] at hd
    exact Odd.of_dvd_nat hodd hd
  have hbot : Kb = ⊥ := by
    by_contra hne
    have h1 : Nat.card Kb ≠ 1 := fun h => hne (Subgroup.card_eq_one.1 h)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    haveI : Fact p.Prime := ⟨hp⟩
    have hGam := S.card_Gam hCs
    have hpG : p ∣ 2 ^ 8 * 3 ^ 3 * 5 ^ 2 * 7 := by
      have := hpd.trans (Subgroup.card_subgroup_dvd_card Kb)
      rw [hGam] at this; norm_num; exact this
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd (Odd.of_dvd_nat hodd' hpd) (by decide)
    have hcases : p = 3 ∨ p = 5 ∨ p = 7 := by
      rcases (Nat.Prime.dvd_mul hp).1 hpG with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
              (hp.dvd_of_dvd_pow h)) hp2
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
            (hp.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h))
    rcases hcases with rfl | rfl | rfl
    · exact (ptok3.not_dvd S hCs hMA hMAi hMB hMBi Kb hodd') hpd
    · exact (ptok5.not_dvd S hCs hMA hMAi hMB hMBi Kb hodd') hpd
    · exact (ptok7.not_dvd S hCs hMA hMAi hMB hMBi Kb hodd') hpd
  intro k hk
  have hkc : k ∈ S.Cs := hKle hk
  have hmem : f ⟨k, hkc⟩ ∈ Kb := Subgroup.mem_map.2 ⟨⟨k, hkc⟩, (Subgroup.mem_subgroupOf).2 hk, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  have hz : (⟨k, hkc⟩ : S.Cs) ∈ S.zsub := (QuotientGroup.eq_one_iff _).1 hmem
  exact (S.mem_zsub).1 hz

/-- **hO**: an odd normal subgroup of `C_G(w)` is central in `G` -/
theorem hO_of_JSetup (S : JSetup D) (hCs : Nat.card S.Cs ≤ 6048000) (hMA : S.MA = Inst.MA)
    (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB) (hMBi : S.MBi = Inst.MBi)
    (K : Subgroup G) (hKle : K ≤ S.Cs) (hKn : ∀ c ∈ S.Cs, ∀ k ∈ K, c * k * c⁻¹ ∈ K)
    (hodd : Odd (Nat.card K)) : ∀ k ∈ K, ∀ g : G, k * g = g * k := by
  intro k hk g
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hO_zpowers S hCs hMA hMAi hMB hMBi K hKle hKn hodd k hk)
  have hm' : D.z ^ m = k := hm
  rw [← hm']
  exact (Commute.zpow_left (D.hzc g).symm m).eq

end CFSG.LeanEval.Ore.M.C5B
