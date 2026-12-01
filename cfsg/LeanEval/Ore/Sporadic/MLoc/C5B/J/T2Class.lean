module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T2

/-!
# C5B-J: involutions and squares of order-4 elements of `C(w)`, up to `C(w)`-conjugacy

`invol_class`: every involution `t` of `Cs` is `Cs`-conjugate to `1`, `w`, `v'` or `v''` (given elements
`xw, xvp, xvpp ∈ Cs` of order dividing 2 acting by the matrices of the words `Ww, Wvp, Wvpp`).
`sq_class`: the square of every element of order 4 of `Cs` is `Cs`-conjugate to `w` or `v'`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData T2

variable {G : Type*} [Group G] {D : HeisData G} [Finite G] {S : JSetup D}

theorem z_pow_eq_one_of_sq {x : G} {k : ℕ} (hx : x ^ 2 = 1) (h : (x * D.z ^ k) ^ 2 = 1) :
    D.z ^ k = 1 := by
  have hc : Commute x (D.z ^ k) := Commute.pow_right (D.hzc x) k
  rw [hc.mul_pow, hx, one_mul] at h
  have h5 : (D.z ^ k) ^ 5 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← D.orderOf_z, pow_orderOf_eq_one, one_pow]
  calc D.z ^ k = ((D.z ^ k) ^ 2) ^ 3 * ((D.z ^ k) ^ 5)⁻¹ := by group
    _ = 1 := by rw [h, h5]; simp

theorem JSetup.eq_of_Act_sq (hCs : Nat.card S.Cs ≤ 6048000) {x y : G} (hx : x ∈ S.Cs) (hy : y ∈ S.Cs)
    {M : List (List ℕ)} (hxM : Act D x M) (hyM : Act D y M) (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1) :
    x = y := by
  obtain ⟨k, hk⟩ := S.eq_zpow_of_Act hCs hx hy hxM hyM
  have : D.z ^ k = 1 := z_pow_eq_one_of_sq hx2 (by rw [← hk]; exact hy2)
  rw [hk, this, mul_one]

theorem T2Hyp.act_word (hT : T2Hyp S) (W : List ℕ) : Act D (wordElt S.a S.b W) (wm W) := by
  have := Act_word D S.a S.b S.MA S.MAi S.MB S.MBi S.ha S.hb S.hai S.hbi W
  unfold wm
  rw [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi] at this
  exact this

/-- conjugation by a word -/
theorem T2Hyp.act_conj_word (hT : T2Hyp S) (U : List ℕ) {t : G} {M : List (List ℕ)} (ht : Act D t M) :
    Act D (wordElt S.a S.b U * t * (wordElt S.a S.b U)⁻¹)
      (mmul (wm (invWord U)) (mmul M (wm U))) := by
  have h1 := Act_mul D (hT.act_word U) ht
  have h2 : Act D (wordElt S.a S.b (invWord U)) (wm (invWord U)) := hT.act_word _
  have e : wordElt S.a S.b (invWord U) = (wordElt S.a S.b U)⁻¹ := S.wordElt_inv U
  rw [e] at h2
  exact Act_mul D h1 h2

theorem JSetup.mem_Cs_conj (hT : T2Hyp S) (U : List ℕ) {t : G} (ht : t ∈ S.Cs) :
    wordElt S.a S.b U * t * (wordElt S.a S.b U)⁻¹ ∈ S.Cs :=
  S.Cs.mul_mem (S.Cs.mul_mem (S.wordElt_mem_Cs U) ht) (S.Cs.inv_mem (S.wordElt_mem_Cs U))

theorem JSetup.mpow_two_of_sq (hT : T2Hyp S) {i : ℕ} {t : G} (hA : Act D t (Lat i))
    (hM : WFM (Lat i)) (h : t ^ 2 = 1) : mpow (Lat i) 2 = idM := by
  have := Act_pow hA 2
  rw [h] at this
  exact Act_unique S.hω (Act_one D) this WFM_idM (WFM_mpow _ _) |>.symm

theorem wfm_Lat {i : ℕ} (hi : i < 256) : WFM (Lat i) := by
  have := wfRow_all
  rw [List.all_eq_true] at this
  have := this i (List.mem_range.2 hi)
  simp only [wfRow] at this
  exact of_decide_eq_true this

/-- **involutions of `Cs`** are `Cs`-conjugate to `1`, `w`, `v'` or `v''` -/
theorem JSetup.invol_class (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {t : G} (ht : t ∈ S.Cs)
    (ht2 : t ^ 2 = 1) {xw xvp xvpp : G} (hw : xw ∈ S.Cs) (hvp : xvp ∈ S.Cs) (hvpp : xvpp ∈ S.Cs)
    (aw : Act D xw (wm Ww)) (avp : Act D xvp (wm Wvp)) (avpp : Act D xvpp (wm Wvpp))
    (sw : xw ^ 2 = 1) (svp : xvp ^ 2 = 1) (svpp : xvpp ^ 2 = 1) :
    ∃ c ∈ S.Cs, c * t * c⁻¹ = 1 ∨ c * t * c⁻¹ = xw ∨ c * t * c⁻¹ = xvp ∨ c * t * c⁻¹ = xvpp := by
  obtain ⟨m, hm1, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 1) (i := orderOf t)).1
    (by simpa using orderOf_dvd_of_pow_eq_one ht2)
  obtain ⟨c, hc, i, hi, hA⟩ := S.exists_conj_Lat hT hCs ht hm
  have hM2 : mpow (Lat i) 2 = idM := by
    refine S.mpow_two_of_sq hT hA (wfm_Lat hi) ?_
    rw [pow_two] at ht2 ⊢
    have : c * t * c⁻¹ * (c * t * c⁻¹) = c * (t * t) * c⁻¹ := by group
    rw [this, ht2]; group
  have hok := invOK_all
  rw [List.all_eq_true] at hok
  have hok := hok i (List.mem_range.2 hi)
  simp only [invOK, hM2, beq_self_eq_true, if_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hok
  obtain ⟨hlt, heq⟩ := hok
  set p := invData.getD i (9, []) with hp
  have hx := (hT.act_conj_word p.2 hA)
  rw [heq] at hx
  have hxC := S.mem_Cs_conj hT p.2 (S.Cs.mul_mem (S.Cs.mul_mem hc ht) (S.Cs.inv_mem hc))
  have hsq : (wordElt S.a S.b p.2 * (c * t * c⁻¹) * (wordElt S.a S.b p.2)⁻¹) ^ 2 = 1 := by
    rw [conj_pow]
    have : (c * t * c⁻¹) ^ 2 = 1 := by
      rw [conj_pow, ht2]; group
    rw [this]; group
  refine ⟨wordElt S.a S.b p.2 * c, S.Cs.mul_mem (S.wordElt_mem_Cs _) hc, ?_⟩
  have e : wordElt S.a S.b p.2 * c * t * (wordElt S.a S.b p.2 * c)⁻¹ =
      wordElt S.a S.b p.2 * (c * t * c⁻¹) * (wordElt S.a S.b p.2)⁻¹ := by group
  rw [e]
  have h4 : p.1 < 4 := hlt
  interval_cases h : p.1
  · left; exact S.eq_of_Act_sq hCs hxC S.Cs.one_mem hx (by simpa [target] using Act_one D) hsq (by simp)
  · right; left; exact S.eq_of_Act_sq hCs hxC hw hx (by simpa [target] using aw) hsq sw
  · right; right; left; exact S.eq_of_Act_sq hCs hxC hvp hx (by simpa [target] using avp) hsq svp
  · right; right; right; exact S.eq_of_Act_sq hCs hxC hvpp hx (by simpa [target] using avpp) hsq svpp

/-- **squares of elements of order 4**: `Cs`-conjugate to `w` or `v'` -/
theorem JSetup.sq_class (hT : T2Hyp S) (hCs : Nat.card S.Cs ≤ 6048000) {g : G} (hg : g ∈ S.Cs)
    (hord : orderOf g = 4) {xw xvp : G} (hw : xw ∈ S.Cs) (hvp : xvp ∈ S.Cs)
    (aw : Act D xw (wm Ww)) (avp : Act D xvp (wm Wvp)) (sw : xw ^ 2 = 1) (svp : xvp ^ 2 = 1) :
    ∃ c ∈ S.Cs, c * g ^ 2 * c⁻¹ = xw ∨ c * g ^ 2 * c⁻¹ = xvp := by
  obtain ⟨c, hc, i, hi, hA⟩ := S.exists_conj_Lat hT hCs hg (n := 2) (by rw [hord]; norm_num)
  have g4 : g ^ 4 = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have g2 : g ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by rw [hord]; norm_num)
  have hconj : ∀ n : ℕ, (c * g * c⁻¹) ^ n = c * g ^ n * c⁻¹ := fun n => conj_pow
  have hM4 : mpow (Lat i) 4 = idM := by
    have := Act_pow hA 4
    rw [hconj, g4] at this
    have h1 : c * (1 : G) * c⁻¹ = 1 := by group
    rw [h1] at this
    exact (Act_unique S.hω (Act_one D) this WFM_idM (WFM_mpow _ _)).symm
  have hM2 : mpow (Lat i) 2 ≠ idM := by
    intro h
    have h2 : Act D ((c * g * c⁻¹) ^ 2) idM := by have := Act_pow hA 2; rw [h] at this; exact this
    have hcg : c * g * c⁻¹ ∈ S.Cs := S.Cs.mul_mem (S.Cs.mul_mem hc hg) (S.Cs.inv_mem hc)
    have h22 : ((c * g * c⁻¹) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, hconj, g4]; group
    have := S.eq_of_Act_sq hCs (S.Cs.pow_mem hcg 2) S.Cs.one_mem h2 (Act_one D) h22 (by simp)
    rw [hconj] at this
    apply g2
    have : c⁻¹ * (c * g ^ 2 * c⁻¹) * c = 1 := by rw [this]; group
    simpa [mul_assoc] using this
  have hok := sqOK_all
  rw [List.all_eq_true] at hok
  have hok := hok i (List.mem_range.2 hi)
  simp only [sqOK, hM4, hM2, beq_iff_eq, if_true, if_false, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨hlt, heq⟩ := hok
  set p := sqData.getD i (9, []) with hp
  have hcg : c * g * c⁻¹ ∈ S.Cs := S.Cs.mul_mem (S.Cs.mul_mem hc hg) (S.Cs.inv_mem hc)
  have hx := hT.act_conj_word p.2 (Act_pow hA 2)
  rw [heq] at hx
  have hxC := S.mem_Cs_conj hT p.2 (S.Cs.pow_mem hcg 2)
  have hsq : (wordElt S.a S.b p.2 * (c * g * c⁻¹) ^ 2 * (wordElt S.a S.b p.2)⁻¹) ^ 2 = 1 := by
    rw [conj_pow, ← pow_mul, hconj, g4]; group
  refine ⟨wordElt S.a S.b p.2 * c, S.Cs.mul_mem (S.wordElt_mem_Cs _) hc, ?_⟩
  have e : wordElt S.a S.b p.2 * c * g ^ 2 * (wordElt S.a S.b p.2 * c)⁻¹ =
      wordElt S.a S.b p.2 * (c * g * c⁻¹) ^ 2 * (wordElt S.a S.b p.2)⁻¹ := by
    rw [hconj]; group
  rw [e]
  rcases hlt with h1 | h1
  · left; exact S.eq_of_Act_sq hCs hxC hw hx (by rw [h1]; simpa [target] using aw) hsq sw
  · right; exact S.eq_of_Act_sq hCs hxC hvp hx (by rw [h1]; simpa [target] using avp) hsq svp

end CFSG.LeanEval.Ore.M.C5B
