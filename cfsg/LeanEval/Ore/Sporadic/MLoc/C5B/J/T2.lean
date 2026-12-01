module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2Check

/-!
# C5B-J: the Sylow 2-subgroup `T₂` of `Γ = C(w)/⟨z⟩`

For a `JSetup` whose matrices are the literals `MA0, MAi0, MB0, MBi0`, the table `T2.rows` (256 matrices)
is the matrix table of a subgroup `T ≤ Γ` of order `256 = |Γ|₂`; so every 2-element of `C(w)` is conjugate
in `C(w)` to an element acting on `Q/Z` by one of the 256 matrices.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData T2
open scoped Pointwise

variable {G : Type*} [Group G] {D : HeisData G} [Finite G]

/-- the setup carries the literal matrices -/
structure T2Hyp (S : JSetup D) : Prop where
  hMA : S.MA = MA0
  hMAi : S.MAi = MAi0
  hMB : S.MB = MB0
  hMBi : S.MBi = MBi0

variable {S : JSetup D}

theorem T2Hyp.genMat (hT : T2Hyp S) (k : ℕ) : S.genMat Gw k = wm (JSetup.genWord Gw k) := by
  unfold JSetup.genMat T2.wm
  rw [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi]

theorem T2Hyp.genMat_eq (hT : T2Hyp S) {k : ℕ} (hk : k < 2 * Gw.length) :
    S.genMat Gw k = GM.getD k [] := by
  rw [hT.genMat, GM_eq]
  simp [List.getD_eq_getElem?_getD, hk]

namespace JSetup

theorem rowOK_of {i : ℕ} (hi : i < 256) : rowOK i = true := by
  have := rowOK_all
  rw [List.all_eq_true] at this
  exact this i (List.mem_range.2 hi)

theorem exists_T2 (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) :
    ∃ T : Subgroup S.Gam, Nat.card T = 256 ∧
      (∀ γ ∈ T, ∃ i < 256, S.Reach γ (Lat i)) ∧ (∀ i < 256, ∃ γ ∈ T, S.Reach γ (Lat i)) := by
  have hlen := rows_length
  have h := S.exists_table_subgroup hCs Gw rows
    (by have := rowOK_of (show 0 < 256 by norm_num); simpa [rowOK, Lat] using this)
    (by
      intro i hi hpos
      have := rowOK_of (show i < 256 by omega)
      simp only [rowOK, Lat, if_neg (by omega : ¬ i = 0), Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at this
      obtain ⟨⟨h1, h2⟩, h3⟩ := this
      refine ⟨h1, h2, ?_⟩
      rw [hT.genMat_eq h2]
      exact h3)
    (by
      intro i hi k hk
      have := clRow_all
      rw [List.all_eq_true] at this
      have := this i (List.mem_range.2 (by omega))
      simp only [clRow, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at this
      obtain ⟨h1, h2⟩ := this k hk
      exact ⟨(Tab.getD k []).getD i 0, by omega, by rw [hT.genMat_eq hk]; exact h2⟩)
    (by
      intro i hi
      have := wfRow_all
      rw [List.all_eq_true] at this
      have := this i (List.mem_range.2 (by omega))
      simp only [wfRow] at this
      exact of_decide_eq_true this)
    rows_nodup (by omega)
  rw [hlen] at h
  exact h


theorem fact2 : (1209600 : ℕ).factorization 2 = 8 := by
  have : (1209600 : ℕ) = 2 ^ 8 * 4725 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem card_Gam (hCs : Nat.card S.Cs ≤ 6048000) : Nat.card S.Gam = 1209600 := by
  have h : Nat.card S.Cs = Nat.card S.Gam * Nat.card S.zsub :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup S.zsub
  have h1 : Nat.card S.zsub = 5 := by
    have hle : Subgroup.zpowers D.z ≤ S.Cs := by rw [Subgroup.zpowers_le]; exact S.z_mem_Cs
    unfold zsub
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers, D.orderOf_z]
  rw [S.card_Cs hCs, h1] at h
  omega

theorem exists_conj_Lat (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {g : G} (hg : g ∈ S.Cs) {n : ℕ}
    (hord : orderOf g = 2 ^ n) : ∃ c ∈ S.Cs, ∃ i < 256, Act D (c * g * c⁻¹) (Lat i) := by
  obtain ⟨T, hTc, hTup, -⟩ := S.exists_T2 hT hCs
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 S.Gam := Sylow.ofCard T (by rw [hTc, card_Gam hCs, fact2]; norm_num)
  have hP : (P : Subgroup S.Gam) = T := rfl
  let g0 : S.Cs := ⟨g, hg⟩
  let γ : S.Gam := QuotientGroup.mk g0
  have hγ : orderOf γ ∣ 2 ^ n := by
    have h1 : orderOf γ ∣ orderOf g0 := orderOf_map_dvd (QuotientGroup.mk' S.zsub) g0
    have h2 : orderOf g0 = orderOf g := Subgroup.orderOf_mk g hg
    rw [← hord, ← h2]; exact h1
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hγ
  have hpg : IsPGroup 2 (Subgroup.zpowers γ) := IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hm])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq S.Gam Q P
  have hmem : c * γ * c⁻¹ ∈ T := by
    have h1 := Subgroup.smul_mem_pointwise_smul γ (MulAut.conj c) (Q : Subgroup S.Gam) (hQ (Subgroup.mem_zpowers γ))
    have h2 : (MulAut.conj c) • (Q : Subgroup S.Gam) = T := by
      rw [← hP, ← hc, Sylow.smul_def]; rfl
    rw [h2] at h1
    simpa [MulAut.smul_def] using h1
  obtain ⟨i, hi, c1, hc1, hA⟩ := hTup _ hmem
  obtain ⟨c0, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨(c0 : G), c0.2, i, hi, ?_⟩
  have hq : (QuotientGroup.mk (c0 * g0 * c0⁻¹) : S.Gam) = QuotientGroup.mk c1 := by
    rw [← hc1]; simp [γ]
  have hz := (QuotientGroup.eq).1 hq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
  obtain ⟨m, hm⟩ := D.zpow_exists_nat (-k)
  have hx : (c0 : G) * g * (c0 : G)⁻¹ = (c1 : G) * D.z ^ m := by
    rw [← hm]
    have hk' : ((c0 * g0 * c0⁻¹)⁻¹ * c1 : S.Cs) = ((D.z ^ k : G) : G) := hk.symm
    have : ((c0 : G) * g * (c0 : G)⁻¹)⁻¹ * (c1 : G) = D.z ^ k := by
      simpa [g0] using hk'
    have h2 : (c1 : G) = ((c0 : G) * g * (c0 : G)⁻¹) * D.z ^ k := by
      rw [← this]; group
    rw [h2]; group
  rw [hx]
  exact Act_zpow _ _ _ hA

end JSetup

end CFSG.LeanEval.Ore.M.C5B
