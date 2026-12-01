module

public import LeanEval.Ore.Sporadic.B5B.CoverCheck
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2
public import LeanEval.Ore.Sporadic.MLoc.C5B.H2C

/-!
# B5B-2: every 2-element of `X = C_G(v'')` is `X`-conjugate to one of 13 representatives

Setting: `D : HeisData G` (so `z` is central in `G`), `S : JSetup D` with the literal matrices (`T2Hyp S`),
`|C_G(w)| ≤ 6048000`, and `|G| ∣ 5^7 · 1209600`.  `tEl S` is the 2-part of the word `v'' = (abb)³`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open HeisData T2 Pointwise

variable {G : Type*} [Group G] [Finite G] {D : HeisData G}

/-- the `k`-th representative: the 2-part of the word `repW k` -/
@[expose] noncomputable def repEl (S : JSetup D) (k : ℕ) : G :=
  (wordElt S.a S.b (repW.getD k [])) ^ 25

/-- `v''`, the 2-part of the word `(abb)³` (it is representative number 2) -/
@[expose] noncomputable def tEl (S : JSetup D) : G := repEl S 2

/-- Representative number `2` has matrix `Vm`. -/
theorem repM_two : repM 2 = Vm := rfl

/-- Representative matrices satisfy `m ^ 8 = 1` and `m ^ 25 = m` (kernel check). -/
theorem repChk_of {k : ℕ} (hk : k < 13) : mpow (repM k) 8 = idM ∧ mpow (repM k) 25 = repM k := by
  have := repChk_all
  rw [List.all_eq_true] at this
  have := this k (List.mem_range.2 hk)
  simpa [repChk, Bool.and_eq_true, beq_iff_eq] using this

/-- `Vm` squares to the identity matrix. -/
theorem Vm_sq : mpow Vm 2 = idM := by decide +kernel

/-- Unpacked form of `rowChk`: the `i`-th lattice row is conjugate to a representative commuting with `Vm`. -/
theorem rowChk_of {i : ℕ} (hi : i < 256) :
    commV (Lat i) = true ∧ commV (wm (rowCw.getD i [])) = true ∧ rowCls.getD i 0 < 13 ∧
      mmul (wm (invWord (rowCw.getD i []))) (mmul (Lat i) (wm (rowCw.getD i []))) =
        repM (rowCls.getD i 0) := by
  have := rowChk_all
  rw [List.all_eq_true] at this
  have := this i (List.mem_range.2 hi)
  simp only [rowChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨h1, h2, h3, h4⟩

namespace Cov

variable {S : JSetup D}

/-- The word element `wordElt a b W` acts as the matrix `wm W`. -/
theorem Act_wm (hT : T2Hyp S) (W : List ℕ) : Act D (wordElt S.a S.b W) (wm W) := by
  have := Act_word D S.a S.b S.MA S.MAi S.MB S.MBi S.ha S.hb S.hai S.hbi W
  rw [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi] at this
  exact this

/-- `repEl S k` acts as the matrix `repM k`. -/
theorem Act_repEl (hT : T2Hyp S) {k : ℕ} (hk : k < 13) : Act D (repEl S k) (repM k) := by
  have h := Act_pow (Act_wm hT (repW.getD k [])) 25
  have e := (repChk_of hk).2
  unfold repM at e
  rw [e] at h
  exact h

/-- `repEl S k` lies in `S.Cs`. -/
theorem repEl_mem (k : ℕ) : repEl S k ∈ S.Cs :=
  Subgroup.pow_mem _ (S.wordElt_mem_Cs _) 25

/-- `(z ^ j) ^ 25 = 1`. -/
theorem pow_five_eq_one (j : ℕ) : (D.z ^ j) ^ 25 = 1 := by
  rw [← pow_mul]
  have : j * 25 = 5 * (5 * j) := by ring
  rw [this, pow_mul, D.hz5, one_pow]

/-- an element of `Cs` acting by the identity matrix is a power of `z` -/
theorem eq_zpow_of_Act_one (hCs : Nat.card S.Cs ≤ 6048000) {g : G} (hg : g ∈ S.Cs)
    (h : Act D g idM) : ∃ j : ℕ, g = D.z ^ j := by
  obtain ⟨j, hj⟩ := S.eq_zpow_of_Act hCs (one_mem S.Cs) hg (Act_one D) h
  exact ⟨j, by simpa using hj⟩

/-- `(repEl S k) ^ 8 = 1`. -/
theorem repEl_pow_eight (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {k : ℕ} (hk : k < 13) :
    repEl S k ^ 8 = 1 := by
  have h1 := Act_pow (Act_wm hT (repW.getD k [])) 8
  have e := (repChk_of hk).1
  unfold repM at e
  rw [e] at h1
  obtain ⟨j, hj⟩ := eq_zpow_of_Act_one hCs (Subgroup.pow_mem _ (S.wordElt_mem_Cs _) 8) h1
  unfold repEl
  rw [← pow_mul, mul_comm, pow_mul, hj, pow_five_eq_one]

/-- `repEl S k` has order a power of 2. -/
theorem orderOf_repEl (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {k : ℕ} (hk : k < 13) :
    ∃ m, orderOf (repEl S k) = 2 ^ m := by
  have hd : orderOf (repEl S k) ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one (repEl_pow_eight hT hCs hk)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨m, hm⟩

/-- `tEl S` squares to `1`. -/
theorem tEl_sq (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) : tEl S * tEl S = 1 := by
  have h1 := Act_pow (Act_wm hT Wvpp) 2
  have e := Vm_sq
  unfold Vm at e
  rw [e] at h1
  obtain ⟨j, hj⟩ := eq_zpow_of_Act_one hCs (Subgroup.pow_mem _ (S.wordElt_mem_Cs _) 2) h1
  unfold tEl repEl
  have : (repW.getD 2 [] : List ℕ) = Wvpp := rfl
  rw [this, ← sq, ← pow_mul, mul_comm, pow_mul, hj, pow_five_eq_one]

/-- `tEl S` acts as `Vm`. -/
theorem Act_tEl (hT : T2Hyp S) : Act D (tEl S) Vm := Act_repEl hT (by norm_num : 2 < 13)

/-- an element of `Cs` whose action matrix commutes with that of `v''` commutes with `tEl` -/
theorem comm_tEl (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {c : G} (hc : c ∈ S.Cs)
    {M : List (List ℕ)} (hcM : Act D c M) (hM : commV M = true) : c * tEl S = tEl S * c := by
  have ht := Act_tEl hT
  have htm : tEl S ∈ S.Cs := repEl_mem 2
  have e : mmul M Vm = mmul Vm M := by
    have := hM; unfold commV at this; exact (beq_iff_eq).1 this
  have h1 : Act D (c * tEl S) (mmul Vm M) := Act_mul D hcM ht
  have h2 : Act D (tEl S * c) (mmul M Vm) := Act_mul D ht hcM
  rw [e] at h2
  obtain ⟨k, hk⟩ := S.eq_zpow_of_Act hCs (S.Cs.mul_mem hc htm) (S.Cs.mul_mem htm hc) h1 h2
  -- t * c = c * t * z^k, so c⁻¹ t c = t z^k
  have hconj : c⁻¹ * tEl S * c = tEl S * D.z ^ k := by
    calc c⁻¹ * tEl S * c = c⁻¹ * (tEl S * c) := by group
      _ = c⁻¹ * (c * tEl S * D.z ^ k) := by rw [hk]
      _ = tEl S * D.z ^ k := by group
  have hsq : (c⁻¹ * tEl S * c) * (c⁻¹ * tEl S * c) = 1 := by
    calc (c⁻¹ * tEl S * c) * (c⁻¹ * tEl S * c) = c⁻¹ * (tEl S * tEl S) * c := by group
      _ = 1 := by rw [tEl_sq hT hCs]; group
  rw [hconj] at hsq
  have hzz : D.z ^ (2 * k) = 1 := by
    have hc2 : Commute (tEl S) (D.z ^ k) := Commute.pow_right (D.hzc _) k
    have hsq2 : (tEl S * D.z ^ k) ^ 2 = 1 := by rw [pow_two]; exact hsq
    rw [hc2.mul_pow, pow_two (tEl S), tEl_sq hT hCs, one_mul, ← pow_mul] at hsq2
    rw [mul_comm]; exact hsq2
  have h5 : 5 ∣ 2 * k := by rw [← D.orderOf_z]; exact orderOf_dvd_of_pow_eq_one hzz
  have h5k : 5 ∣ k := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h5)
  obtain ⟨m, rfl⟩ := h5k
  have : D.z ^ (5 * m) = 1 := by rw [pow_mul, D.hz5, one_pow]
  rw [this, mul_one] at hk
  exact hk.symm

/-- Two 2-elements of `S.Cs` acting by the same matrix are equal. -/
theorem eq_of_Act_two (hCs : Nat.card S.Cs ≤ 6048000) {g h : G} (hg : g ∈ S.Cs) (hh : h ∈ S.Cs)
    {M : List (List ℕ)} (hgM : Act D g M) (hhM : Act D h M) {a b : ℕ}
    (hoa : orderOf g = 2 ^ a) (hob : orderOf h = 2 ^ b) : g = h := by
  obtain ⟨k, hk⟩ := S.eq_zpow_of_Act hCs hg hh hgM hhM
  have hgz : Commute g (D.z ^ k) := Commute.pow_right (D.hzc g) k
  have hzk : D.z ^ k = g⁻¹ * h := by rw [hk]; group
  have hgh : Commute g h := by rw [hk]; exact (Commute.refl g).mul_right hgz
  have hdv : orderOf (D.z ^ k) ∣ 2 ^ (a + b) := by
    rw [hzk]
    refine (Commute.orderOf_mul_dvd_lcm hgh.inv_left).trans ?_
    rw [orderOf_inv, hoa, hob]
    exact Nat.lcm_dvd (pow_dvd_pow 2 (Nat.le_add_right a b)) (pow_dvd_pow 2 (Nat.le_add_left b a))
  have h5 : orderOf (D.z ^ k) ∣ 5 := (orderOf_pow_dvd k).trans (by rw [D.orderOf_z])
  have hcop : Nat.Coprime 5 (2 ^ (a + b)) := Nat.Coprime.pow_right _ (by norm_num)
  have h1 : orderOf (D.z ^ k) ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd h5 hdv
  have h2 : D.z ^ k = 1 := orderOf_eq_one_iff.1 (Nat.dvd_one.1 h1)
  rw [hk, h2, mul_one]

/-- Elements of `S.Cs` whose image lies in `T` act as one of the `256` lattice matrices `Lat i`. -/
theorem mem_T_act (T : Subgroup S.Gam) (hTup : ∀ γ ∈ T, ∃ i < 256, S.Reach γ (Lat i)) {q : G}
    (hq : q ∈ S.Cs) (hqT : (QuotientGroup.mk ⟨q, hq⟩ : S.Gam) ∈ T) : ∃ i < 256, Act D q (Lat i) := by
  obtain ⟨i, hi, g, hg, hA⟩ := hTup _ hqT
  have hmk := (QuotientGroup.eq).1 hg
  rw [JSetup.mem_zsub] at hmk
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmk
  obtain ⟨m, hm⟩ := D.zpow_exists_nat (-k)
  refine ⟨i, hi, ?_⟩
  have hq' : q = (g : G) * D.z ^ m := by
    rw [← hm]
    have h1 : D.z ^ k = q⁻¹ * (g : G) := hk
    have : (g : G) * D.z ^ (-k) = q := by rw [zpow_neg, h1]; group
    exact this.symm
  rw [hq']
  exact Act_zpow _ _ _ hA

/-- Conjugation preserves order. -/
theorem orderOf_conj_eq (x h : G) : orderOf (x * h * x⁻¹) = orderOf h := by
  have := MulEquiv.orderOf_eq (MulAut.conj x) h
  simpa [MulAut.conj_apply] using this

/-- **B5B-2 (cover).**  Every 2-element `h` of `C_G(v'')` is conjugate, by an element commuting with `v''`,
to one of the 13 representatives `repEl S k`. -/
theorem exists_conj_rep (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000)
    (hG : Nat.card G ∣ 5 ^ 7 * 1209600) {h : G} (hh : h * tEl S = tEl S * h) {n : ℕ}
    (hord : orderOf h = 2 ^ n) :
    ∃ x : G, x * tEl S = tEl S * x ∧ ∃ k < 13, x * h * x⁻¹ = repEl S k := by
  obtain ⟨T, hTc, hTup, -⟩ := S.exists_T2 hT hCs
  let K' : Subgroup S.Cs := T.comap (QuotientGroup.mk' S.zsub)
  have hK'c : Nat.card K' = 1280 := by
    have h1 := K'.card_mul_index
    have h2 : K'.index = T.index := Subgroup.index_comap_of_surjective T (QuotientGroup.mk'_surjective _)
    have h3 := T.card_mul_index
    rw [hTc, JSetup.card_Gam (S := S) hCs] at h3
    rw [S.card_Cs hCs, h2] at h1
    have hidx : T.index = 4725 := by omega
    rw [hidx] at h1
    omega
  let Kh : Subgroup G := K'.map S.Cs.subtype
  have hKh : Nat.card Kh = 1280 := by
    rw [Subgroup.card_map_of_injective S.Cs.subtype_injective, hK'c]
  let X' : Subgroup G := Subgroup.centralizer ({tEl S} : Set G)
  have hKX : Kh ≤ X' := by
    rintro q ⟨k, hk, rfl⟩
    obtain ⟨i, hi, hA⟩ := mem_T_act T hTup k.2 (by exact hk)
    have := (rowChk_of hi).1
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact comm_tEl hT hCs k.2 hA this
  have hdvd : Nat.card X' ∣ 5 ^ 7 * 1209600 :=
    (Subgroup.card_subgroup_dvd_card X').trans hG
  have hfX : (Nat.card X').factorization 2 = 8 := by
    have hne : Nat.card X' ≠ 0 := Nat.card_pos.ne'
    have h1 : (Nat.card X').factorization 2 ≤ (5 ^ 7 * 1209600 : ℕ).factorization 2 :=
      (Nat.factorization_le_iff_dvd hne (by norm_num)).2 hdvd 2
    rw [two_part_C_z] at h1
    have h2 : (1280 : ℕ).factorization 2 ≤ (Nat.card X').factorization 2 := by
      have : 1280 ∣ Nat.card X' := hKh ▸ Subgroup.card_dvd_of_le hKX
      exact (Nat.factorization_le_iff_dvd (by norm_num) hne).2 this 2
    have h3 : (1280 : ℕ).factorization 2 = 8 := by
      have : (1280 : ℕ) = 2 ^ 8 * 5 := by norm_num
      rw [this]; exact factorization_two_mul_odd 8 5 (by decide)
    omega
  let H' : Subgroup X' := Kh.subgroupOf X'
  have hH' : Nat.card H' = 1280 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKX).toEquiv, hKh]
  have hfH : (Nat.card H').factorization 2 = 8 := by
    rw [hH']
    have : (1280 : ℕ) = 2 ^ 8 * 5 := by norm_num
    rw [this]; exact factorization_two_mul_odd 8 5 (by decide)
  have hhX : h ∈ X' := by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact hh
  let f : X' := ⟨h, hhX⟩
  have hf : IsPGroup 2 (Subgroup.zpowers f) := by
    refine IsPGroup.of_card (n := n) ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord]
  obtain ⟨s, hs⟩ := exists_conj_into_of_two_part (S := X') H' (hfX.trans hfH.symm) f hf
  have hsm : ((s⁻¹ * f * s : X') : G) ∈ Kh := hs
  have hst : (s : G) * tEl S = tEl S * (s : G) := Subgroup.mem_centralizer_singleton_iff.1 s.2
  set x : G := (s : G)⁻¹ with hx
  have hxt : x * tEl S = tEl S * x := (show Commute (s : G) (tEl S) from hst).inv_left.eq
  have hq : x * h * x⁻¹ ∈ Kh := by
    have : ((s⁻¹ * f * s : X') : G) = x * h * x⁻¹ := by
      simp [f, x]
    rw [← this]; exact hsm
  obtain ⟨k0, hk0, hk0e⟩ := hq
  obtain ⟨i, hi, hA⟩ := mem_T_act T hTup k0.2 (by exact hk0)
  have hqk : (k0 : G) = x * h * x⁻¹ := hk0e
  obtain ⟨hc1, hc2, hc3, hc4⟩ := rowChk_of hi
  -- conjugate by the word
  set cw := rowCw.getD i [] with hcw
  set c : G := wordElt S.a S.b cw with hc
  have hcC : c ∈ S.Cs := S.wordElt_mem_Cs cw
  have hAc : Act D c (wm cw) := Act_wm hT cw
  have hci : c⁻¹ = wordElt S.a S.b (invWord cw) := (S.wordElt_inv cw).symm
  have hAci : Act D c⁻¹ (wm (invWord cw)) := by rw [hci]; exact Act_wm hT _
  have hA1 : Act D (c * (k0 : G) * c⁻¹) (mmul (wm (invWord cw)) (mmul (Lat i) (wm cw))) :=
    Act_mul D (Act_mul D hAc hA) hAci
  rw [hc4] at hA1
  set k := rowCls.getD i 0 with hkdef
  have hrep := Act_repEl hT hc3
  have hq1C : c * (k0 : G) * c⁻¹ ∈ S.Cs :=
    S.Cs.mul_mem (S.Cs.mul_mem hcC k0.2) (S.Cs.inv_mem hcC)
  have hord1 : orderOf (c * (k0 : G) * c⁻¹) = 2 ^ n := by
    rw [orderOf_conj_eq, hqk, orderOf_conj_eq, hord]
  obtain ⟨m, hm⟩ := orderOf_repEl hT hCs hc3
  have heq := eq_of_Act_two hCs hq1C (repEl_mem k) hA1 hrep hord1 hm
  refine ⟨c * x, ?_, k, hc3, ?_⟩
  · have hct := comm_tEl hT hCs hcC hAc hc2
    calc c * x * tEl S = c * (x * tEl S) := by group
      _ = c * (tEl S * x) := by rw [hxt]
      _ = (c * tEl S) * x := by group
      _ = (tEl S * c) * x := by rw [hct]
      _ = tEl S * (c * x) := by group
  · rw [← heq, hqk]
    group

end Cov

end CFSG.LeanEval.Ore.M.C5B.B5B
