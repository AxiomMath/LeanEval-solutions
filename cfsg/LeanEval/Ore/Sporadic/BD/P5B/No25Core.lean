module

public import LeanEval.Ore.Sporadic.BD.P5B.No25Dec
public import LeanEval.Ore.Sporadic.BD.P5B.No25Gam

/-!
# `Γ`-level proof of `gam_no_V4_avoiding_neg`

For `x̄, ȳ ∈ T` (the Sylow `2`-table), commuting with an element `ω̄` of order `5`: by `V4Chk`/`Z4Chk`
either one of `x̄, ȳ, x̄ȳ` is `-1`, or the character idempotents of `⟨x̄,ȳ⟩` give a nilpotent
`ω̄ - 1` of rank `≤ 3`, contradicting `rank (ω̄ - 1) ≥ 4` (`rank5_ge_four`, via the Sylow `5`-table).
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData T2 No25

variable {G : Type*} [Group G] [Finite G] {D : HeisData G} {S : JSetup D}

theorem wfm_Lat5 {i : ℕ} (hi : i < 25) : WFM (T5.Lat5 i) := by
  have := T5.wfRow_all
  rw [List.all_eq_true] at this
  have := this i (List.mem_range.2 hi)
  simp only [T5.wfRow] at this
  exact of_decide_eq_true this

theorem lat5_zero : T5.Lat5 0 = idM := by decide +kernel

theorem WFM_wordMat (hT : T2Hyp S) (W : List ℕ) : WFM (wordMat S.MA S.MAi S.MB S.MBi W) := by
  have hl : ∀ s, WFM (letterM S.MA S.MAi S.MB S.MBi s) := by
    intro s
    rw [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi]
    match s with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | n + 3 => show WFM MBi0; decide +kernel
  have : ∀ (W : List ℕ) (acc : List (List ℕ)), WFM acc →
      WFM (W.foldl (fun acc s => mmul (letterM S.MA S.MAi S.MB S.MBi s) acc) acc) := by
    intro W
    induction W with
    | nil => intro acc h; exact h
    | cons s t ih => intro acc h; exact ih _ (WFM_mmul _ _)
  exact this W idM WFM_idM

namespace JSetup

theorem Reach_exists (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) (γ : S.Gam) :
    ∃ M, WFM M ∧ S.Reach γ M := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨W, hW⟩ := S.exists_word hCs g.2
  exact ⟨_, WFM_wordMat hT W, g, rfl, hW⟩

theorem Reach_wbar (hw : Act D S.w negM) : S.Reach S.wbar negM := ⟨_, rfl, hw⟩

/-- elements of `Γ` commute iff their matrices commute (in the direction we use) -/
theorem toMat_comm (hCs : Nat.card S.Cs ≤ 6048000) {γ δ : S.Gam} {A B : List (List ℕ)}
    (wA : WFM A) (wB : WFM B) (hA : S.Reach γ A) (hB : S.Reach δ B) (h : γ * δ = δ * γ) :
    toMat A * toMat B = toMat B * toMat A := by
  have h1 := Reach_mul hA hB
  have h2 := Reach_mul hB hA
  rw [h] at h1
  have := S.Reach_unique_mat hCs h1 h2 (WFM_mmul _ _) (WFM_mmul _ _)
  have := congrArg toMat this
  rw [toMat_mmul, toMat_mmul] at this
  exact this.symm

/-- an element of order dividing `5` of `Γ` has `rank (Ω - 1) ≥ 4` -/
theorem rank_ge_four (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {ω : S.Gam} (hω5 : ω ^ 5 = 1)
    (hω : ω ≠ 1) {M : List (List ℕ)} (wM : WFM M) (hM : S.Reach ω M) :
    4 ≤ (toMat M - 1).rank := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ω
  have hg5 : ((g : G)) ^ 5 ∈ Subgroup.zpowers D.z := by
    have : (QuotientGroup.mk g : S.Gam) ^ 5 = 1 := hω5
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
    exact (S.mem_zsub).1 this
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hg5
  have hord : orderOf (g : G) ∣ 5 ^ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    have : (g : G) ^ (5 ^ 2) = ((g : G) ^ 5) ^ 5 := by rw [← pow_mul]; norm_num
    rw [this, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, D.hz5, one_zpow]
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 hord
  obtain ⟨c, hc, i, hi, hA⟩ := S.exists_conj_Lat5 hT hCs g.2 hn
  obtain ⟨M2, wM2, hM2⟩ := S.Reach_exists hT hCs (QuotientGroup.mk ⟨c, hc⟩)
  obtain ⟨M2', wM2', hM2'⟩ := S.Reach_exists hT hCs (QuotientGroup.mk ⟨c, hc⟩ : S.Gam)⁻¹
  have hconj : S.Reach (QuotientGroup.mk ⟨c, hc⟩ * QuotientGroup.mk g * (QuotientGroup.mk ⟨c, hc⟩)⁻¹)
      (T5.Lat5 i) := by
    refine ⟨⟨c * g * c⁻¹, S.Cs.mul_mem (S.Cs.mul_mem hc g.2) (S.Cs.inv_mem hc)⟩, ?_, hA⟩
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]; rfl
  have h2 := Reach_mul (Reach_mul hM2 hM) hM2'
  have hLat : T5.Lat5 i = mmul M2' (mmul M M2) :=
    S.Reach_unique_mat hCs hconj h2 (wfm_Lat5 hi) (WFM_mmul _ _)
  have hinv := Reach_mul hM2' hM2
  rw [inv_mul_cancel] at hinv
  have hUU : mmul M2 M2' = idM := S.Reach_unique_mat hCs hinv Reach_one (WFM_mmul _ _) WFM_idM
  have hUU' : toMat M2 * toMat M2' = 1 := by rw [← toMat_mmul, hUU, toMat_idM]
  have hUU'' : toMat M2' * toMat M2 = 1 := mul_eq_one_comm.1 hUU'
  have hi1 : 1 ≤ i := by
    by_contra h0
    have h0' : i = 0 := by omega
    subst h0'
    rw [lat5_zero] at hconj
    have := S.Reach_unique_el hCs hconj Reach_one
    have := (conj_eq_one_iff).1 this
    exact hω this
  have hr := No25.rank5_ge_four i hi1 hi
  have hmat : toMat (T5.Lat5 i) - 1 = toMat M2' * (toMat M - 1) * toMat M2 := by
    rw [hLat, toMat_mmul, toMat_mmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      hUU'', mul_assoc]
  rw [hmat, rank_conj _ _ _ hUU''] at hr
  exact hr

/-- no element of order `5` of `Γ` commutes with elements whose matrices carry a good idempotent family -/
theorem no_omega (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {ω : S.Gam} (hω5 : ω ^ 5 = 1)
    (hω : ω ≠ 1) {co : List (List ℕ)} {B1 B2 B3 : List (List ℕ)}
    (hB : ∃ β : S.Gam, S.Reach β B1 ∧ WFM B1 ∧ β * ω = ω * β)
    (hC : ∃ β : S.Gam, S.Reach β B2 ∧ WFM B2 ∧ β * ω = ω * β)
    (hD : ∃ β : S.Gam, S.Reach β B3 ∧ WFM B3 ∧ β * ω = ω * β)
    (hF : FamOK co idM B1 B2 B3) : False := by
  obtain ⟨M, wM, hM⟩ := S.Reach_exists hT hCs ω
  have h4 := S.rank_ge_four hT hCs hω5 hω wM hM
  have hΩ5 : toMat M ^ 5 = 1 := by
    have := Reach_pow hM 5
    rw [hω5] at this
    have := S.Reach_unique_mat hCs this Reach_one (WFM_mpow _ _) WFM_idM
    rw [← toMat_mpow, this, toMat_idM]
  have hN5 : (toMat M - 1) ^ 5 = 0 := by
    have := sub_pow_char_of_commute (R := M6) (p := 5) (x := toMat M) (y := 1) (Commute.one_right _)
    rw [this, hΩ5, one_pow, sub_self]
  have hc : ∀ {β : S.Gam} {B : List (List ℕ)}, S.Reach β B → WFM B → β * ω = ω * β →
      (toMat M - 1) * toMat B = toMat B * (toMat M - 1) := by
    intro β B hβ wB hc
    have := S.toMat_comm hCs wB wM hβ hM hc
    rw [Matrix.sub_mul, Matrix.mul_sub, this]
    simp
  obtain ⟨β1, h1, w1, c1⟩ := hB
  obtain ⟨β2, h2, w2, c2⟩ := hC
  obtain ⟨β3, h3, w3, c3⟩ := hD
  have := rank_le_three_of_FamOK hF hN5 (by rw [toMat_idM]; simp) (hc h1 w1 c1) (hc h2 w2 c2)
    (hc h3 w3 c3)
  omega

theorem isPGroup_two_closure {H : Type*} [Group H] [Finite H] {x y : H} (hxy : x * y = y * x)
    (hx : x ^ 4 = 1) (hy : y ^ 4 = 1) : IsPGroup 2 (Subgroup.closure ({x, y} : Set H)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Commute x y := hxy
  have ex : ∀ n : ℕ, (x ^ n) ^ 4 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
  have ey : ∀ n : ℕ, (y ^ n) ^ 4 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have key : ∀ g ∈ Subgroup.closure ({x, y} : Set H), ∃ i j : ℕ, g = x ^ i * y ^ j := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | hg
      · exact ⟨1, 0, by simp⟩
      · rw [Set.mem_singleton_iff] at hg; subst hg; exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul g h _ _ hg hh =>
      obtain ⟨i, j, rfl⟩ := hg
      obtain ⟨i', j', rfl⟩ := hh
      refine ⟨i + i', j + j', ?_⟩
      have : y ^ j * x ^ i' = x ^ i' * y ^ j := (hc.symm.pow_pow j i').eq
      rw [pow_add, pow_add, mul_assoc, ← mul_assoc (y ^ j), this]; group
    | inv g _ hg =>
      obtain ⟨i, j, rfl⟩ := hg
      refine ⟨3 * i, 3 * j, ?_⟩
      apply inv_eq_of_mul_eq_one_right
      have h1 : (x ^ i * y ^ j) * (x ^ (3 * i) * y ^ (3 * j)) = x ^ (4 * i) * y ^ (4 * j) := by
        have : y ^ j * x ^ (3 * i) = x ^ (3 * i) * y ^ j := (hc.symm.pow_pow j (3 * i)).eq
        calc (x ^ i * y ^ j) * (x ^ (3 * i) * y ^ (3 * j))
            = x ^ i * (y ^ j * x ^ (3 * i)) * y ^ (3 * j) := by group
          _ = x ^ i * (x ^ (3 * i) * y ^ j) * y ^ (3 * j) := by rw [this]
          _ = x ^ (i + 3 * i) * y ^ (j + 3 * j) := by group
          _ = x ^ (4 * i) * y ^ (4 * j) := by ring_nf
      rw [h1, mul_comm 4 i, mul_comm 4 j, pow_mul, pow_mul, ex, ey]; simp
  rw [IsPGroup.iff_orderOf]
  intro g
  obtain ⟨i, j, hg⟩ := key g g.2
  have h4 : (g : H) ^ 4 = 1 := by
    rw [hg, (Commute.pow_pow hc i j).mul_pow, ex, ey]; simp
  have hd : orderOf g ∣ 2 ^ 2 :=
    orderOf_dvd_of_pow_eq_one (n := 4) (Subtype.ext (by simpa using h4))
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨k, hk⟩

open scoped Pointwise in
/-- a commuting pair of elements of order dividing `4` of `Γ` is conjugate into the Sylow `2`-table -/
theorem exists_conj_T (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {x y : S.Gam} (hxy : x * y = y * x)
    (hx : x ^ 4 = 1) (hy : y ^ 4 = 1) :
    ∃ c : S.Gam, (∃ i < 256, S.Reach (c * x * c⁻¹) (Lat i)) ∧ (∃ j < 256, S.Reach (c * y * c⁻¹) (Lat j)) := by
  obtain ⟨T, hTc, hTup, -⟩ := S.exists_T2 hT hCs
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 S.Gam := Sylow.ofCard T (by rw [hTc, S.card_Gam hCs, fact2]; norm_num)
  have hP : (P : Subgroup S.Gam) = T := rfl
  have hpg := isPGroup_two_closure hxy hx hy
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq S.Gam Q P
  have h2 : (MulAut.conj c) • (Q : Subgroup S.Gam) = T := by
    rw [← hP, ← hc, Sylow.smul_def]; rfl
  have hmem : ∀ g ∈ Subgroup.closure ({x, y} : Set S.Gam), c * g * c⁻¹ ∈ T := by
    intro g hg
    have h1 := Subgroup.smul_mem_pointwise_smul g (MulAut.conj c) (Q : Subgroup S.Gam) (hQ hg)
    rw [h2] at h1
    simpa [MulAut.smul_def] using h1
  obtain ⟨i, hi, hix⟩ := (fun h => hTup _ h) (hmem x (Subgroup.subset_closure (by simp)))
  obtain ⟨j, hj, hjy⟩ := (fun h => hTup _ h) (hmem y (Subgroup.subset_closure (by simp)))
  exact ⟨c, ⟨i, hi, hix⟩, ⟨j, hj, hjy⟩⟩

theorem wbar_central (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) (hw : Act D S.w negM)
    (c : S.Gam) : c * S.wbar = S.wbar * c := by
  obtain ⟨M, wM, hM⟩ := S.Reach_exists hT hCs c
  have hwb := S.Reach_wbar hw
  have h1 := Reach_mul hM hwb
  have h2 := Reach_mul hwb hM
  have hneg : WFM negM := by decide +kernel
  have : mmul negM M = mmul M negM := by
    apply toMat_inj (WFM_mmul _ _) (WFM_mmul _ _)
    rw [toMat_mmul, toMat_mmul, toMat_negM]
    simp
  rw [this] at h1
  exact S.Reach_unique_el hCs h1 h2

theorem core_T (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) (hw : Act D S.w negM)
    (ω x y : S.Gam) {i j : ℕ} (hi : i < 256) (hj : j < 256)
    (hXi : S.Reach x (Lat i)) (hYj : S.Reach y (Lat j)) (hω5 : ω ^ 5 = 1) (hω : ω ≠ 1)
    (hxω : x * ω = ω * x) (hyω : y * ω = ω * y) (hxy : x * y = y * x)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1 ∨ y ^ 2 = x) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hyx : y ≠ x) :
    x = S.wbar ∨ y = S.wbar ∨ x * y = S.wbar := by
  have wX := wfm_Lat hi
  have wY := wfm_Lat hj
  have hwb := S.Reach_wbar hw
  have hXX : mmul (Lat i) (Lat i) = idM := by
    have h := Reach_mul hXi hXi
    rw [← pow_two, hx2] at h
    exact S.Reach_unique_mat hCs h Reach_one (WFM_mmul _ _) WFM_idM
  have hXne : Lat i ≠ idM := by
    intro h; rw [h] at hXi; exact hx1 (S.Reach_unique_el hCs hXi Reach_one)
  have hYne : Lat j ≠ idM := by
    intro h; rw [h] at hYj; exact hy1 (S.Reach_unique_el hCs hYj Reach_one)
  have hij : i ≠ j := by
    intro h; subst h; exact hyx (S.Reach_unique_el hCs hYj hXi)
  have hcomm : mmul (Lat i) (Lat j) = mmul (Lat j) (Lat i) := by
    have h1 := Reach_mul hXi hYj
    have h2 := Reach_mul hYj hXi
    rw [hxy] at h1
    exact (S.Reach_unique_mat hCs h1 h2 (WFM_mmul _ _) (WFM_mmul _ _)).symm
  have hi' : i ∈ invIdx := by
    rcases inv_complete i hi hXX with h | h
    · subst h; exact absurd lat_zero hXne
    · exact h
  have hXneg : Lat i = negM → x = S.wbar := fun h => by
    rw [h] at hXi; exact S.Reach_unique_el hCs hXi hwb
  have hYneg : Lat j = negM → y = S.wbar := fun h => by
    rw [h] at hYj; exact S.Reach_unique_el hCs hYj hwb
  rcases hy2 with hy2 | hy2
  · have hYY : mmul (Lat j) (Lat j) = idM := by
      have h := Reach_mul hYj hYj
      rw [← pow_two, hy2] at h
      exact S.Reach_unique_mat hCs h Reach_one (WFM_mmul _ _) WFM_idM
    have hj' : j ∈ invIdx := by
      rcases inv_complete j hj hYY with h | h
      · subst h; exact absurd lat_zero hYne
      · exact h
    rcases v4_all i hi' j hj' hcomm hij with h | h | h | hF
    · exact Or.inl (hXneg h)
    · exact Or.inr (Or.inl (hYneg h))
    · refine Or.inr (Or.inr ?_)
      have := Reach_mul hXi hYj
      rw [← hcomm, h] at this
      exact S.Reach_unique_el hCs this hwb
    · exfalso
      refine no_omega (S := S) hT hCs hω5 hω (co := coV4) (B1 := Lat i) (B2 := Lat j)
        (B3 := mmul (Lat i) (Lat j)) ⟨x, hXi, wX, hxω⟩ ⟨y, hYj, wY, hyω⟩
        ⟨x * y, ?_, WFM_mmul _ _, ?_⟩ hF
      · have := Reach_mul hXi hYj
        rwa [← hcomm] at this
      · rw [mul_assoc, hyω, ← mul_assoc, hxω, mul_assoc]
  · have hYYX : mmul (Lat j) (Lat j) = Lat i := by
      have h := Reach_mul hYj hYj
      rw [← pow_two, hy2] at h
      exact S.Reach_unique_mat hCs h hXi (WFM_mmul _ _) wX
    have hj' : j ∈ ord4Idx :=
      ord4_complete j hj (by rw [hYYX]; exact hXne) (by rw [hYYX]; exact hXX)
    rcases z4_all j hj' with h | hF
    · left; apply hXneg; rw [← hYYX]; exact h
    · exfalso
      refine no_omega (S := S) hT hCs hω5 hω (co := coZ4) (B1 := Lat j) (B2 := mmul (Lat j) (Lat j))
        (B3 := mmul (Lat j) (mmul (Lat j) (Lat j))) ⟨y, hYj, wY, hyω⟩
        ⟨y * y, Reach_mul hYj hYj, WFM_mmul _ _, ?_⟩ ⟨y * y * y, Reach_mul (Reach_mul hYj hYj) hYj,
          WFM_mmul _ _, ?_⟩ hF
      · rw [mul_assoc, hyω, ← mul_assoc, hyω, mul_assoc]
      · have h : Commute y ω := hyω
        exact ((h.mul_left h).mul_left h).eq

/-- **the `Γ`-fact**: a subgroup of order `4` of `C_Γ(ω)`, `ω` of order `5`, contains `-1` -/
theorem gam_no_V4 (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) (hw : Act D S.w negM)
    (ω x y : S.Gam) (hω5 : ω ^ 5 = 1) (hω : ω ≠ 1)
    (hxω : x * ω = ω * x) (hyω : y * ω = ω * y) (hxy : x * y = y * x)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1 ∨ y ^ 2 = x) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hyx : y ≠ x) :
    x = S.wbar ∨ y = S.wbar ∨ x * y = S.wbar := by
  have hx4 : x ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hx2, one_pow]
  have hy4 : y ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    rcases hy2 with h | h
    · rw [h, one_pow]
    · rw [h, hx2]
  obtain ⟨c, ⟨i, hi, hix⟩, ⟨j, hj, hjy⟩⟩ := S.exists_conj_T hT hCs hxy hx4 hy4
  let φ : S.Gam ≃* S.Gam := MulAut.conj c
  have e : ∀ g, φ g = c * g * c⁻¹ := fun g => rfl
  have hφw : φ S.wbar = S.wbar := by
    rw [e, wbar_central hT hCs hw c, mul_assoc, mul_inv_cancel, mul_one]
  have key := S.core_T hT hCs hw (φ ω) (φ x) (φ y) hi hj (by rw [e]; exact hix) (by rw [e]; exact hjy)
    (by rw [← map_pow, hω5, map_one]) (fun h => hω (φ.injective (by rw [h, map_one])))
    (by rw [← map_mul, ← map_mul, hxω]) (by rw [← map_mul, ← map_mul, hyω])
    (by rw [← map_mul, ← map_mul, hxy])
    (by rw [← map_pow, hx2, map_one])
    (by
      rcases hy2 with h | h
      · left; rw [← map_pow, h, map_one]
      · right; rw [← map_pow, h])
    (fun h => hx1 (φ.injective (by rw [h, map_one])))
    (fun h => hy1 (φ.injective (by rw [h, map_one])))
    (fun h => hyx (φ.injective h))
  rcases key with h | h | h
  · exact Or.inl (φ.injective (h.trans hφw.symm))
  · exact Or.inr (Or.inl (φ.injective (h.trans hφw.symm)))
  · refine Or.inr (Or.inr (φ.injective ?_))
    rw [map_mul]; exact h.trans hφw.symm

end JSetup

end CFSG.LeanEval.Ore.M.C5B
