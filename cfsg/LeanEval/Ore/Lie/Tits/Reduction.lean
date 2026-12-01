module

public import LeanEval.Ore.Lie.Tits.Cert
public import LeanEval.Ore.Lie.Tits.Gen

/-!
# Ore for the Tits group: case analysis

Every element of `titsD` (`≅ ²F₄(2)′`, order `2^11·3^3·5^2·13`) is a commutator, assuming the
finite certificates of `Tits/Cert.lean`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Tits

open CFSG.Sporadic.Schreier.Tits CFSG.RankThree.PartOne.KE

theorem orderOf_dvd_card_titsD (x : titsD) : orderOf x ∣ 17971200 := by
  rw [← card_titsD]
  exact orderOf_dvd_natCard x

theorem prime_dvd_card_titsD {p : ℕ} (hp : p.Prime) (h : p ∣ 17971200) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 := by
  have h' : p ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 := by norm_num; exact h
  rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h3)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h3)
    · right; right; left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h2)
  · right; right; right
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h1

theorem orderOf_conj' {G : Type*} [Group G] (g x : G) : orderOf (g * x * g⁻¹) = orderOf x := by
  have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
  simpa [MulAut.conj_apply] using this

/-- a subgroup of `titsD` with `p^k` elements, `p^(k+1) ∤ |titsD|`, is a Sylow `p`-subgroup:
every `p`-element is conjugate into it. -/
theorem conj_mem_of_card {p k : ℕ} [Fact p.Prime] {P : Subgroup titsD}
    (hcard : Nat.card P = p ^ k) (hdiv : ¬ p ^ (k + 1) ∣ 17971200) {x : titsD}
    {m : ℕ} (hx : orderOf x = p ^ m) : ∃ g : titsD, g * x * g⁻¹ ∈ P := by
  have hP : IsPGroup p P := IsPGroup.of_card hcard
  have hidx : ¬ p ∣ P.index := by
    intro h
    apply hdiv
    have := Subgroup.card_mul_index P
    rw [hcard, card_titsD] at this
    rw [← this, pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  have hz : IsPGroup p (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hx])
  exact exists_conj_mem_sylow (hP.toSylow hidx) hz

theorem card_fixPts_conj (g x : titsD) :
    Nat.card {i : Fin 1755 // ((g * x * g⁻¹ : titsD) : Equiv.Perm (Fin 1755)) i = i} =
      Nat.card {i : Fin 1755 // (x : Equiv.Perm (Fin 1755)) i = i} := by
  have := card_fixed_conj (x : Equiv.Perm (Fin 1755)) (g : Equiv.Perm (Fin 1755))
  simpa using this

theorem card_fixLines_conj (g x : titsD) :
    Nat.card {l : Fin 2925 // titsDLineAct (g * x * g⁻¹) l = l} =
      Nat.card {l : Fin 2925 // titsDLineAct x l = l} := by
  have := card_fixed_conj (titsDLineAct x) (titsDLineAct g)
  simpa using this


theorem eq_one_of_conj_eq_one {x g : titsD} (h : g * x * g⁻¹ = 1) : x = 1 := by
  have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
  rw [this, h]; group

theorem three_props {x : titsD} (hx : orderOf x = 3) :
    (∀ i : Fin 1755, (x : Equiv.Perm (Fin 1755)) i ≠ i) ∧
      Nat.card {l : Fin 2925 // titsDLineAct x l = l} = 9 := by
  obtain ⟨P, hcard, -, hP⟩ := cert_three
  obtain ⟨g, hg⟩ := conj_mem_of_card (p := 3) (k := 3) (m := 1) (P := P) (by simpa using hcard)
    (by norm_num) (by simpa using hx)
  have hne : g * x * g⁻¹ ≠ 1 := fun h => by
    have := eq_one_of_conj_eq_one h
    rw [this, orderOf_one] at hx; exact absurd hx (by norm_num)
  obtain ⟨h1, h2⟩ := hP _ hg hne
  refine ⟨fun i hi => ?_, by rw [← card_fixLines_conj g x]; exact h2⟩
  apply h1 ((g : Equiv.Perm (Fin 1755)) i)
  have : ((g * x * g⁻¹ : titsD) : Equiv.Perm (Fin 1755)) ((g : Equiv.Perm (Fin 1755)) i) = (g : Equiv.Perm (Fin 1755)) i := by
    simp [Equiv.Perm.mul_apply, hi]
  exact this

theorem five_props' {x : titsD} {m : ℕ} (hm : m ≠ 0) (hx : orderOf x = 5 ^ m) :
    Nat.card {i : Fin 1755 // (x : Equiv.Perm (Fin 1755)) i = i} = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨P, hcard, hP⟩ := cert_five
  obtain ⟨g, hg⟩ := conj_mem_of_card (p := 5) (k := 2) (m := m) (P := P) (by simpa using hcard)
    (by norm_num) hx
  have hne : g * x * g⁻¹ ≠ 1 := fun h => by
    have := eq_one_of_conj_eq_one h
    rw [this, orderOf_one] at hx
    have : 1 < 5 ^ m := Nat.one_lt_pow hm (by norm_num)
    omega
  rw [← card_fixPts_conj g x]
  exact hP _ hg hne

theorem five_props {x : titsD} (hx : orderOf x = 5) :
    Nat.card {i : Fin 1755 // (x : Equiv.Perm (Fin 1755)) i = i} = 5 :=
  five_props' (m := 1) (by norm_num) (by simpa using hx)

theorem thirteen_props {x : titsD} (hx : orderOf x = 13) :
    (∀ i : Fin 1755, (x : Equiv.Perm (Fin 1755)) i ≠ i) ∧ ∀ l : Fin 2925, titsDLineAct x l ≠ l := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨P, hcard, -, hP⟩ := cert_thirteen
  obtain ⟨g, hg⟩ := conj_mem_of_card (p := 13) (k := 1) (m := 1) (P := P) (by simpa using hcard)
    (by norm_num) (by simpa using hx)
  have hne : g * x * g⁻¹ ≠ 1 := fun h => by
    have := eq_one_of_conj_eq_one h
    rw [this, orderOf_one] at hx; exact absurd hx (by norm_num)
  obtain ⟨h1, h2⟩ := hP _ hg hne
  refine ⟨fun i hi => ?_, fun l hl => ?_⟩
  · apply h1 ((g : Equiv.Perm (Fin 1755)) i)
    have : ((g * x * g⁻¹ : titsD) : Equiv.Perm (Fin 1755)) ((g : Equiv.Perm (Fin 1755)) i) = (g : Equiv.Perm (Fin 1755)) i := by
      simp [Equiv.Perm.mul_apply, hi]
    exact this
  · apply h2 (titsDLineAct g l)
    simp [hl]


instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem commute_coe {a b : titsD} (h : Commute a b) :
    Commute (a : Equiv.Perm (Fin 1755)) (b : Equiv.Perm (Fin 1755)) := by
  simpa using h.map titsD.subtype

theorem coe_pow_eq_one {a : titsD} {n : ℕ} (h : a ^ n = 1) :
    (a : Equiv.Perm (Fin 1755)) ^ n = 1 := by
  simpa using congrArg (fun z : titsD => (z : Equiv.Perm (Fin 1755))) h

theorem pow_eq_one_of_orderOf' {a : titsD} {n : ℕ} (h : orderOf a = n) : a ^ n = 1 := by
  rw [← h]; exact pow_orderOf_eq_one a

theorem no_three_five {y z : titsD} (hy : orderOf y = 3) (hz : orderOf z = 5)
    (hc : Commute y z) : False := by
  have h := dvd_card_fixed (α := Fin 1755) (z : Equiv.Perm (Fin 1755)) (y : Equiv.Perm (Fin 1755))
    (commute_coe hc.symm) 3 (coe_pow_eq_one (pow_eq_one_of_orderOf' hy)) (three_props hy).1
  rw [five_props hz] at h
  norm_num at h

theorem no_five_thirteen {y z : titsD} (hy : orderOf y = 5) (hz : orderOf z = 13)
    (hc : Commute y z) : False := by
  have h := dvd_card_fixed (α := Fin 1755) (y : Equiv.Perm (Fin 1755)) (z : Equiv.Perm (Fin 1755))
    (commute_coe hc) 13 (coe_pow_eq_one (pow_eq_one_of_orderOf' hz)) (thirteen_props hz).1
  rw [five_props hy] at h
  norm_num at h

theorem no_three_thirteen {y z : titsD} (hy : orderOf y = 3) (hz : orderOf z = 13)
    (hc : Commute y z) : False := by
  have hz13 : titsDLineAct z ^ 13 = 1 := by
    rw [← map_pow, pow_eq_one_of_orderOf' hz, map_one]
  have h := dvd_card_fixed (titsDLineAct y) (titsDLineAct z) (hc.map titsDLineAct) 13 hz13
    (thirteen_props hz).2
  rw [(three_props hy).2] at h
  norm_num at h


theorem even_case {x : titsD} (h2 : 2 ∣ orderOf x) :
    (∃ g : titsD, g * x * g⁻¹ ∈ Subgroup.centralizer ({titsZD} : Set titsD)) ∨
    (∃ g : titsD, g * x * g⁻¹ ∈ Subgroup.centralizer ({titsTD} : Set titsD)) := by
  set u := x ^ (orderOf x / 2) with hu_def
  have hu : orderOf u = 2 := orderOf_pow_orderOf_div (orderOf_pos x).ne' h2
  have hxu : x * u = u * x := ((Commute.refl x).pow_right _).eq
  have key : ∀ (a c : titsD), c * a * c⁻¹ = u →
      c⁻¹ * x * c ∈ Subgroup.centralizer ({a} : Set titsD) := by
    intro a c hc
    rw [Subgroup.mem_centralizer_singleton_iff]
    have ha : a = c⁻¹ * u * c := by rw [← hc]; group
    rw [ha]
    calc (c⁻¹ * x * c) * (c⁻¹ * u * c) = c⁻¹ * (x * u) * c := by group
      _ = c⁻¹ * (u * x) * c := by rw [hxu]
      _ = (c⁻¹ * u * c) * (c⁻¹ * x * c) := by group
  rcases titsD_involution_conj u hu with hz | ht
  · obtain ⟨c, hc⟩ := isConj_iff.1 hz
    exact Or.inl ⟨c⁻¹, by simpa using key _ c hc⟩
  · obtain ⟨c, hc⟩ := isConj_iff.1 ht
    exact Or.inr ⟨c⁻¹, by simpa using key _ c hc⟩

theorem fixes_zero_of_mem_centralizer_z {g : titsD}
    (hg : g ∈ Subgroup.centralizer ({titsZD} : Set titsD)) :
    (g : Equiv.Perm (Fin 1755)) 0 = 0 := by
  have hcomm : (g : Equiv.Perm (Fin 1755)) * titsZ = titsZ * g := by
    have := Subgroup.mem_centralizer_singleton_iff.1 hg
    simpa [titsZD] using congrArg Subtype.val this
  have hH : (g : Equiv.Perm (Fin 1755)) ∈ titsH := by
    rw [← titsD_centralizer_z]
    exact Subgroup.mem_inf.2 ⟨g.2, Subgroup.mem_centralizer_singleton_iff.2 hcomm⟩
  obtain ⟨s, hs, hsg⟩ := Subgroup.mem_map.1 (titsH_le_stab hH)
  rw [titsPointStab_eq_stabilizer] at hs
  have h0 : s • (0 : Fin 1755) = 0 := hs
  rw [← hsg]
  exact h0

theorem orderOf_dvd_of_mem_centralizer_z {y : titsD}
    (hy : y ∈ Subgroup.centralizer ({titsZD} : Set titsD)) : orderOf y ∣ 10240 := by
  have := orderOf_dvd_natCard (⟨y, hy⟩ : Subgroup.centralizer ({titsZD} : Set titsD))
  rwa [Subgroup.orderOf_mk, card_centralizer_titsZD] at this

theorem orderOf_dvd_of_mem_centralizer_t {y : titsD}
    (hy : y ∈ Subgroup.centralizer ({titsTD} : Set titsD)) : orderOf y ∣ 1536 := by
  have := orderOf_dvd_natCard (⟨y, hy⟩ : Subgroup.centralizer ({titsTD} : Set titsD))
  rwa [Subgroup.orderOf_mk, titsD_centralizer_t.2.1] at this


theorem mem_stab_iff {g : titsD} : g ∈ titsPointStab ↔ (g : Equiv.Perm (Fin 1755)) 0 = 0 := by
  rw [titsPointStab_eq_stabilizer]
  exact Iff.rfl

theorem exists_conj_fixes_zero {x : titsD} (hx : ∃ i : Fin 1755, (x : Equiv.Perm (Fin 1755)) i = i) :
    ∃ g : titsD, g * x * g⁻¹ ∈ titsPointStab := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨g, hg⟩ := titsDPoint_transitive i
  refine ⟨g⁻¹, ?_⟩
  rw [mem_stab_iff]
  have hg' : (g : Equiv.Perm (Fin 1755)) 0 = i := hg
  have : ((g⁻¹ * x * g⁻¹⁻¹ : titsD) : Equiv.Perm (Fin 1755)) 0 = 0 := by
    simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hg', hi]
    exact (Equiv.Perm.inv_eq_iff_eq.2 hg'.symm)
  exact this

theorem fiveD_mem_stab : fiveD ∈ titsPointStab := by
  obtain ⟨s, hs, hsg⟩ := Subgroup.mem_map.1 (titsH_le_stab titsFive_mem_titsH)
  have : s = fiveD := Subtype.ext hsg
  rwa [this] at hs

theorem orderOf_fiveD : orderOf fiveD = 5 :=
  (Subgroup.orderOf_coe fiveD).symm.trans orderOf_titsFive

theorem five_trick {x : titsD} (h5 : 5 ∣ orderOf x) (hx : x ∈ titsPointStab) :
    ∃ h : titsD, h ∈ titsPointStab ∧ h * x * h⁻¹ ∈ Subgroup.centralizer ({fiveD} : Set titsD) := by
  set K := titsPointStab with hK
  set xK : K := ⟨x, hx⟩ with hxK
  set fK : K := ⟨fiveD, fiveD_mem_stab⟩ with hfK
  have hxo : orderOf xK = orderOf x := Subgroup.orderOf_mk _ _
  have hfo : orderOf fK = 5 := by rw [hfK, Subgroup.orderOf_mk, orderOf_fiveD]
  set y : K := xK ^ (orderOf xK / 5) with hy
  have hyo : orderOf y = 5 := orderOf_pow_orderOf_div (orderOf_pos xK).ne' (by rwa [hxo])
  set A : Subgroup K := Subgroup.zpowers fK with hA
  have hAcard : Nat.card A = 5 := by rw [hA, Nat.card_zpowers, hfo]
  have hAp : IsPGroup 5 A := IsPGroup.of_card (n := 1) (by simpa using hAcard)
  have hKcard : Nat.card K = 10240 := card_titsPointStab
  have hidx : ¬ 5 ∣ A.index := by
    intro h
    have := Subgroup.card_mul_index A
    rw [hAcard, hKcard] at this
    obtain ⟨m, hm⟩ := h
    rw [hm] at this
    omega
  have hyp : IsPGroup 5 (Subgroup.zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hyo]; norm_num)
  obtain ⟨h, hh⟩ := exists_conj_mem_sylow (hAp.toSylow hidx) hyp
  rw [IsPGroup.toSylow_coe] at hh
  set y' : K := h * y * h⁻¹ with hy'
  have hy'o : orderOf y' = 5 := by rw [hy', orderOf_conj', hyo]
  have hzle : Subgroup.zpowers y' ≤ A := (Subgroup.zpowers_le).2 hh
  have hzcard : Nat.card (Subgroup.zpowers y') = 5 := by rw [Nat.card_zpowers, hy'o]
  have hzeq : Subgroup.zpowers y' = A :=
    Subgroup.eq_of_le_of_card_ge hzle (by rw [hzcard, hAcard])
  have hfmem : fK ∈ Subgroup.zpowers y' := by
    rw [hzeq]; exact Subgroup.mem_zpowers fK
  have hcomm : Commute (h * xK * h⁻¹) y' := by
    have : y' = (h * xK * h⁻¹) ^ (orderOf xK / 5) := by
      rw [hy', hy, conj_pow]
    rw [this]
    exact (Commute.refl _).pow_right _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hfmem
  have hcomm2 : Commute (h * xK * h⁻¹) fK := by
    rw [← hk]
    exact hcomm.zpow_right k
  refine ⟨(h : titsD), h.2, ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  have := congrArg (fun z : K => (z : titsD)) hcomm2.eq
  simpa [hfK] using this


theorem good_two {x : titsD} (h : orderOf x ∣ 2 ^ 11) : x ∈ commutatorSet titsD := by
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  have hcard : Nat.card (titsSylow : Subgroup titsD) = 2 ^ 11 := by
    rw [coe_titsSylow, card_subgroupOf_titsD titsS_le_titsD, titsQS_facts.2.2.2]
    norm_num
  obtain ⟨g, hg⟩ := conj_mem_of_card (p := 2) (k := 11) (m := m) hcard (by norm_num) hm
  exact commSet_of_conj g (cert_two _ hg)

theorem good_of_stab_five {x : titsD} (h5 : 5 ∣ orderOf x) (hx : x ∈ titsPointStab) :
    x ∈ commutatorSet titsD := by
  obtain ⟨h, hh, hc⟩ := five_trick h5 hx
  have hmem : h * x * h⁻¹ ∈ titsPointStab := by
    exact titsPointStab.mul_mem (titsPointStab.mul_mem hh hx) (titsPointStab.inv_mem hh)
  exact commSet_of_conj h (cert_C5 _ hc (mem_stab_iff.1 hmem))

theorem mixed_false {x : titsD} {p d : ℕ} (hp : p = 3 ∨ p = 5 ∨ p = 13)
    (hd : d = 3 ∨ d = 5 ∨ d = 13) (hpd : p ≠ d) (hpn : p ∣ orderOf x) (hdn : d ∣ orderOf x) :
    False := by
  have hy : orderOf (x ^ (orderOf x / p)) = p := orderOf_pow_orderOf_div (orderOf_pos x).ne' hpn
  have hz : orderOf (x ^ (orderOf x / d)) = d := orderOf_pow_orderOf_div (orderOf_pos x).ne' hdn
  have hc : Commute (x ^ (orderOf x / p)) (x ^ (orderOf x / d)) := Commute.pow_pow_self _ _ _
  rcases hp with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  · exact hpd rfl
  · exact no_three_five hy hz hc
  · exact no_three_thirteen hy hz hc
  · exact no_three_five hz hy hc.symm
  · exact hpd rfl
  · exact no_five_thirteen hy hz hc
  · exact no_three_thirteen hz hy hc.symm
  · exact no_five_thirteen hz hy hc.symm
  · exact hpd rfl

theorem titsD_good (x : titsD) : x ∈ commutatorSet titsD := by
  have hn0 : 0 < orderOf x := orderOf_pos x
  have hdvd : orderOf x ∣ 17971200 := orderOf_dvd_card_titsD x
  by_cases hn1 : orderOf x = 1
  · have : x = 1 := orderOf_eq_one_iff.1 hn1
    exact mem_commutatorSet_iff.2 ⟨1, 1, by simp [this]⟩
  by_cases h2 : 2 ∣ orderOf x
  · rcases even_case h2 with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hord : orderOf (g * x * g⁻¹) = orderOf x := orderOf_conj' g x
      have hd10240 : orderOf x ∣ 10240 := hord ▸ orderOf_dvd_of_mem_centralizer_z hg
      have hst : g * x * g⁻¹ ∈ titsPointStab := mem_stab_iff.2 (fixes_zero_of_mem_centralizer_z hg)
      by_cases h5 : 5 ∣ orderOf x
      · exact commSet_of_conj g (good_of_stab_five (hord ▸ h5) hst)
      · have hcop : Nat.Coprime (orderOf x) 5 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5).symm
        have : orderOf x ∣ 2 ^ 11 := hcop.dvd_of_dvd_mul_right (by norm_num at hd10240 ⊢; exact hd10240)
        exact good_two this
    · exact commSet_of_conj g (cert_Ct _ hg)
  · -- odd order
    set p := (orderOf x).minFac with hp
    have hpp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ orderOf x := Nat.minFac_dvd _
    have hp4 := prime_dvd_card_titsD hpp (hpn.trans hdvd)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hpn)
    have hp3 : p = 3 ∨ p = 5 ∨ p = 13 := by omega
    by_cases hpow : ∀ d : ℕ, d.Prime → d ∣ orderOf x → d = p
    · obtain ⟨m, hxp⟩ : ∃ m : ℕ, orderOf x = p ^ m :=
        ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn0.ne' (fun {d} hd hdn => hpow d hd hdn)⟩
      have hm : m ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hxp
        exact hn1 hxp
      rcases hp3 with h3 | h5 | h13
      · rw [h3] at hxp
        obtain ⟨P, hcard, hPc, -⟩ := cert_three
        obtain ⟨g, hg⟩ := conj_mem_of_card (p := 3) (k := 3) (P := P) (by simpa using hcard)
          (by norm_num) hxp
        exact commSet_of_conj g (hPc _ hg)
      · rw [h5] at hxp
        have hfix := five_props' hm hxp
        have hex : ∃ i : Fin 1755, (x : Equiv.Perm (Fin 1755)) i = i := by
          have : 0 < Nat.card {i : Fin 1755 // (x : Equiv.Perm (Fin 1755)) i = i} := by
            rw [hfix]; norm_num
          obtain ⟨⟨i, hi⟩⟩ := (Nat.card_pos_iff.1 this).1
          exact ⟨i, hi⟩
        obtain ⟨g, hg⟩ := exists_conj_fixes_zero hex
        have h5n : 5 ∣ orderOf (g * x * g⁻¹) := by
          rw [orderOf_conj', hxp]; exact dvd_pow_self 5 hm
        exact commSet_of_conj g (good_of_stab_five h5n hg)
      · rw [h13] at hxp
        obtain ⟨P, hcard, hPc, -⟩ := cert_thirteen
        obtain ⟨g, hg⟩ := conj_mem_of_card (p := 13) (k := 1) (P := P) (by simpa using hcard)
          (by norm_num) hxp
        exact commSet_of_conj g (hPc _ hg)
    · push Not at hpow
      obtain ⟨d, hd, hdn, hdp⟩ := hpow
      have hd4 := prime_dvd_card_titsD hd (hdn.trans hdvd)
      have hd2 : d ≠ 2 := fun h => h2 (h ▸ hdn)
      have hd3 : d = 3 ∨ d = 5 ∨ d = 13 := by omega
      exact (mixed_false hp3 hd3 hdp.symm hpn hdn).elim

end CFSG.LeanEval.Ore.Tits
