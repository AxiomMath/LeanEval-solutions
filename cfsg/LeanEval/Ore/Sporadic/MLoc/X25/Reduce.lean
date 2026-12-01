module

public import LeanEval.Ore.Sporadic.MLoc.X25.GamFacts
public import LeanEval.Ore.Sporadic.MLoc.ExclSplit
public import LeanEval.Ore.Sporadic.B5B.Link

/-!
# X25, Step R: reduction of a candidate with `25 ∣ o`, `3 ∤ o` to a fibre `Ω̃ · Q`

Let `g` be a candidate, `3 ∤ o`, `25 ∣ o`.
1. `o` odd (`NoInvol`), `7 ∤ o` (`X7`).
2. `x = g^{o/5}` has order 5 and is not 5A (`¬GoodRoot`), so by `L5B.h5class_holds` it is conjugate to a power
   of `xFiveB`, which is conjugate to a power of `gz` (`IsConj (xFiveB ^ k) gz`, see `InstanceFinal`).
   As in `X5_of`, `exists_gen_with_root` (with `z := gz`) replaces `g` by a conjugate of a generator
   of `⟨g⟩` with `g^{o/5} = gz`.  Then `g ∈ HG`.
3. `ḡ ∈ HG/Q ≅ Γ` (`JSetup.exists_gam_equiv`) has order dividing `o`, prime to `6`, `≠ 7`
   (`gam_order_cop6`), so is `1` or of order `5`.  `ḡ = 1` gives `g ∈ Q` of exponent 5 (`pow_five_of_mem_Qfull`),
   impossible; so `g^5 ∈ Q`, `g^25 = 1`, `o = 25`.
4. `HG = Cs · Q`: pick `c₀ ∈ Cs` with image `ḡ`; `c₀^5 ∈ ⟨z⟩`, so `c₀` has 5-power order; conjugate in `Cs`
   (`exists_conj_Lat5`) so `c₀ =: Ω` acts by `Lat5 i`; `i ≠ 0` since `ḡ ≠ 1`; `Ω^5 = 1`
   (`Cs_pow_five_eq_one`); `g = Ω r`, `r ∈ Q`.  Also `g^5 ≠ 1` as `o = 25`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster.Generated CFSG.LeanEval.Ore.M

/-- conjugation preserves `NoInvol` -/
theorem noInvol_conj {g : Gmat} (h : NoInvol g) (u : Gmat) : NoInvol (u * g * u⁻¹) := by
  intro w hw hc
  refine h (u⁻¹ * w * u) ?_ ?_
  · rw [← hw]
    simpa [MulAut.conj_apply] using (MulAut.conj u⁻¹).orderOf_eq w
  · have h1 : w * (u * g * u⁻¹) = (u * g * u⁻¹) * w := hc
    calc u⁻¹ * w * u * g = u⁻¹ * (w * (u * g * u⁻¹)) * u := by group
      _ = u⁻¹ * ((u * g * u⁻¹) * w) * u := by rw [h1]
      _ = g * (u⁻¹ * w * u) := by group

theorem orderOf_conj' (g u : Gmat) : orderOf (u * g * u⁻¹) = orderOf g := by
  simpa [MulAut.conj_apply] using (MulAut.conj u).orderOf_eq g

/-- a candidate with `5 ∣ o` has a conjugate in `HG = C(gz)` -/
theorem exists_conj_mem_HG {g : Gmat} (hg : Cand g) (h5 : 5 ∣ orderOf g) :
    ∃ u : Gmat, u * g * u⁻¹ ∈ HG := by
  haveI : Finite Gmat := finite_Gmat'
  obtain ⟨hm, ho, h1⟩ := root_spec' (by norm_num : Nat.Prime 5) h5
  have hnot : ¬ IsConj t5A (g ^ (orderOf g / 5)) := fun h =>
    hg.2.2.1 ⟨_, hm, h1, Or.inr (Or.inr (Or.inl h))⟩
  obtain ⟨k, hk⟩ := L5B.h5class_holds _ ho hnot
  obtain ⟨c, hc⟩ := isConj_iff.1 (B5B.isConj_gz_xFiveB)
  obtain ⟨d, hd⟩ := isConj_iff.1 hk
  have hk5 : ¬ 5 ∣ k := by
    rintro ⟨j, rfl⟩
    apply h1
    have : CFSG.HardMathSupport.Dickson.I271.xFiveB ^ (5 * j) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [this] at hd
    simpa using hd.symm
  have hx : (d * c) * gz ^ k * (d * c)⁻¹ = g ^ (orderOf g / 5) := by
    rw [← hd, ← hc, conj_pow]
    group
  refine ⟨(d * c)⁻¹, ?_⟩
  set u := (d * c)⁻¹ with hu
  have hu' : u * g ^ (orderOf g / 5) * u⁻¹ = gz ^ k := by
    rw [← hx, hu]; group
  have hconj : (u * g * u⁻¹) ^ (orderOf g / 5) = gz ^ k := by
    rw [conj_pow, hu']
  have hmem : u * g * u⁻¹ ∈ Subgroup.centralizer ({gz ^ k} : Set Gmat) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← hconj]
    exact (Commute.self_pow _ _).eq
  rw [centralizer_pow_eq_of_orderOf_five hz5_gz hk5] at hmem
  exact hmem

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000 in
/-- the core of Step R, inside `HG` -/
theorem reduce_in_HG (gh : HG) (hcop : Nat.Coprime (orderOf gh) 6) (h7 : ¬ 7 ∣ orderOf gh)
    (h25 : 25 ∣ orderOf gh) :
    ∃ (c Ω r : HG) (i : ℕ), 0 < i ∧ i < 25 ∧ Ω ∈ JS.Cs ∧ r ∈ Qfull DG ∧
      Act DG Ω (T5.Lat5 i) ∧ Ω ^ 5 = 1 ∧ Ω * r = c * gh * c⁻¹ ∧ (Ω * r) ^ 5 ≠ 1 := by
  haveI : Finite Gmat := finite_Gmat'
  have hCs : Nat.card JS.Cs ≤ 6048000 := JS_hCs (le_of_eq card_inf_gz_gw)
  have hG : Nat.card HG ≤ 5 ^ 7 * 1209600 := le_of_eq card_centralizer_gz
  haveI hQn : (Qfull DG).Normal := JS.normal_Qfull hG
  obtain ⟨f, hf, hfk⟩ := JS.exists_gam_equiv hCs hG
  have hQexp : ∀ q ∈ Qfull DG, q ^ 5 = 1 := pow_five_of_mem_Qfull DG (fun i => by
    rw [DG.hq5 i]; fin_cases i <;> simp [DG, sL])
  obtain ⟨γ, hγ⟩ := hf.2 (QuotientGroup.mk gh)
  have hord : orderOf γ ∣ orderOf gh := by
    rw [← orderOf_injective f hf.1 γ, hγ]
    exact orderOf_map_dvd (QuotientGroup.mk' (Qfull DG)) gh
  have hγ5 : γ ^ 5 = 1 := by
    rcases gam_order_cop6 γ (Nat.Coprime.coprime_dvd_left hord hcop) with h | h | h
    · rw [orderOf_eq_one_iff.1 h]; simp
    · rw [← h]; exact pow_orderOf_eq_one γ
    · exact absurd (h ▸ hord) h7
  have hgh5 : gh ^ 5 ∈ Qfull DG := by
    have h1 : f (γ ^ 5) = (QuotientGroup.mk (gh ^ 5) : HG ⧸ Qfull DG) := by
      rw [map_pow, hγ]; rfl
    rw [hγ5, map_one] at h1
    exact (QuotientGroup.eq_one_iff _).1 h1.symm
  have hgh25 : gh ^ 25 = 1 := by
    rw [show 25 = 5 * 5 by norm_num, pow_mul]; exact hQexp _ hgh5
  have hord25 : orderOf gh = 25 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hgh25) h25
  have hgh5ne : gh ^ 5 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hord25] at this; omega
  obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective γ
  have hfc := hfk c₀
  rw [hγ] at hfc
  have hr' : (c₀ : HG)⁻¹ * gh ∈ Qfull DG := QuotientGroup.eq.1 hfc.symm
  have hc₀5 : ((c₀ ^ 5 : JS.Cs) : HG) ∈ Subgroup.zpowers DG.z := by
    have : (QuotientGroup.mk (c₀ ^ 5) : JS.Gam) = 1 := by
      rw [QuotientGroup.mk_pow]; exact hγ5
    exact JS.mem_zsub.1 ((QuotientGroup.eq_one_iff _).1 this)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hc₀5
  have hc₀5' : (c₀ : HG) ^ 5 = DG.z ^ k := hk.symm
  have hzk5 : (DG.z ^ k) ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, DG.hz5, one_zpow]
  have hc₀25 : (c₀ : HG) ^ 25 = 1 := by
    rw [show 25 = 5 * 5 by norm_num, pow_mul, hc₀5', hzk5]
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1
    (show orderOf (c₀ : HG) ∣ 5 ^ 2 from orderOf_dvd_of_pow_eq_one hc₀25)
  obtain ⟨c, hcCs, i, hi, hA⟩ := JS.exists_conj_Lat5 JS_T2 hCs c₀.2 hn
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : HG, Ω = c * c₀ * c⁻¹ := ⟨_, rfl⟩
  have hΩCs : Ω ∈ JS.Cs := hΩdef ▸ mul_mem (mul_mem hcCs c₀.2) (inv_mem hcCs)
  have hΩ5z : Ω ^ 5 = DG.z ^ k := by
    rw [hΩdef, conj_pow, hc₀5']
    have := (Commute.zpow_right (show Commute c DG.z from DG.hzc c) k).eq
    rw [this]; group
  have hΩ5 : Ω ^ 5 = 1 := by
    apply Cs_pow_five_eq_one Ω (Subgroup.mem_centralizer_singleton_iff.1 hΩCs)
    rw [hΩ5z]; exact Subgroup.mem_zpowers_iff.2 ⟨k, by simp⟩
  obtain ⟨r, hrdef⟩ : ∃ r : HG, r = c * ((c₀ : HG)⁻¹ * gh) * c⁻¹ := ⟨_, rfl⟩
  have hrQ : r ∈ Qfull DG := hrdef ▸ hQn.conj_mem _ hr' c
  have hprod : Ω * r = c * gh * c⁻¹ := by
    rw [hΩdef, hrdef]; group
  have hne : (Ω * r) ^ 5 ≠ 1 := by
    rw [hprod, conj_pow]
    intro h
    apply hgh5ne
    calc gh ^ 5 = c⁻¹ * (c * gh ^ 5 * c⁻¹) * c := by group
      _ = 1 := by rw [h]; group
  refine ⟨c, Ω, r, i, ?_, hi, hΩCs, hrQ, by rw [hΩdef]; exact hA, hΩ5, hprod, hne⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exfalso
    subst h0
    have hid : T5.Lat5 0 = idM := by decide +kernel
    rw [hid] at hA
    obtain ⟨m, hm⟩ := JS.eq_zpow_of_Act hCs (one_mem _) hΩCs (Act_one DG) (by rw [hΩdef]; exact hA)
    have hΩQ : Ω ∈ Qfull DG := by
      rw [hm]
      exact mul_mem (one_mem _) (JSetup.zpowers_le_Qfull (D := DG) (Subgroup.npow_mem_zpowers _ _))
    exact hne (hQexp _ (mul_mem hΩQ hrQ))
  · exact h0

/-- **Step R**: after conjugating, a candidate with `25 ∣ o`, `3 ∤ o` is `Ω * r` with `Ω ∈ Cs` acting on
`Q/Z` by `Lat5 i` (`i ≠ 0`), `Ω^5 = 1`, `r ∈ Q`, `(Ω r)^5 ≠ 1`, still without commuting involutions. -/
theorem reduce (g : Gmat) (hg : Cand g) (h3 : ¬ 3 ∣ orderOf g) (h25 : 25 ∣ orderOf g) :
    ∃ (Ω r : HG) (i : ℕ), 0 < i ∧ i < 25 ∧ Ω ∈ JS.Cs ∧ r ∈ Qfull DG ∧
      Act DG Ω (T5.Lat5 i) ∧ Ω ^ 5 = 1 ∧ (Ω * r) ^ 5 ≠ 1 ∧ NoInvol ((Ω * r : HG) : Gmat) := by
  have h2 : ¬ 2 ∣ orderOf g := X2 g hg h3
  have h7 : ¬ 7 ∣ orderOf g := X7 g hg h3
  have h5 : 5 ∣ orderOf g := Dvd.dvd.trans (by norm_num) h25
  obtain ⟨u, hu⟩ := exists_conj_mem_HG hg h5
  set gh : HG := ⟨u * g * u⁻¹, hu⟩ with hgh
  have hoh : orderOf gh = orderOf g := by
    rw [← orderOf_conj' g u]; exact Subgroup.orderOf_mk _ _
  have hcop : Nat.Coprime (orderOf gh) 6 := by
    rw [hoh, show 6 = 2 * 3 by norm_num]
    exact Nat.Coprime.mul_right
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm)
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm)
  obtain ⟨c, Ω, r, i, hi0, hi, hΩ, hr, hA, h5', hprod, hne⟩ :=
    reduce_in_HG gh hcop (by rwa [hoh]) (by rwa [hoh])
  refine ⟨Ω, r, i, hi0, hi, hΩ, hr, hA, h5', hne, ?_⟩
  rw [hprod]
  have := noInvol_conj (noInvol_conj hg.1 u) (c : Gmat)
  simpa [hgh] using this

end CFSG.LeanEval.Ore.M.C5B.Gmat
