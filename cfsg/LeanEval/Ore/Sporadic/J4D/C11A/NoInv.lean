module

public import LeanEval.Ore.Sporadic.J4D.C11A.Facts

/-!
# J4, 11A: no involution centralises both `q ∈ Q ∖ ⟨qz⟩` and `qz`

`H = C(q) ∩ C(qz)` has order `≤ 242` and contains the central subgroup `A = ⟨q, qz⟩` of order `121`;
so `H` has a unique involution `t`.  Conjugating by `g ∈ Q` keeps `t` in `H` (`[q, g] ∈ ⟨qz⟩`), so
`Q` centralises `t`: impossible (`no_inv_cent_Q`).  Hence `|C(q) ∩ C(qz)|` is odd and divides `121`.
-/

public section

namespace CFSG.LeanEval.Ore.J4D.C11A

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.LeanEval.Ore.J4D Subgroup

theorem no_inv_comm_abs {G : Type*} [Group G] [Finite G] {Q11 : Subgroup G} {q qz t : G}
    (hq : q ∈ Q11) (qz_mem : qz ∈ Q11) (hqZ : q ∉ zpowers qz) (hoq : orderOf q = 11)
    (hoz : orderOf qz = 11) (hcen : ∀ g ∈ Q11, qz * g = g * qz)
    (comm_Q : ∀ {g h : G}, g ∈ Q11 → h ∈ Q11 → ∃ k : ℕ, g * h = h * g * qz ^ k)
    (hC : Nat.card (centralizer ({q} : Set G)) ≤ 242)
    (no_inv_cent_Q : ∀ {s : G}, orderOf s = 2 → ¬ (Q11 ≤ centralizer ({s} : Set G)))
    (ht : orderOf t = 2) (htq : t * q = q * t) (htz : t * qz = qz * t) : False := by
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set Hs : Subgroup G := centralizer ({q} : Set G) ⊓ centralizer ({qz} : Set G) with hHs
  have hqz : q * qz = qz * q := (hcen q hq).symm
  have hH242 : Nat.card Hs ≤ 242 := le_trans (Subgroup.card_le_of_le inf_le_left) hC
  have memH : ∀ {h : G}, h * q = q * h → h * qz = qz * h → h ∈ Hs := fun h1 h2 =>
    ⟨mem_centralizer_singleton_iff.2 h1, mem_centralizer_singleton_iff.2 h2⟩
  set A : Subgroup G := zpowers q ⊔ zpowers qz with hA
  have hpq : IsPGroup 11 (zpowers q) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoq]; simp)
  have hpz : IsPGroup 11 (zpowers qz) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hoz]; simp)
  have hnorm : zpowers q ≤ normalizer (zpowers qz : Set G) := by
    rw [zpowers_le, mem_normalizer_iff]
    intro h
    have hc : ∀ x ∈ zpowers qz, q * x * q⁻¹ = x := by
      intro x hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      rw [mul_inv_eq_iff_eq_mul]
      exact ((Commute.zpow_right (show Commute q qz from hqz) k).eq)
    constructor
    · intro hh; rw [hc h hh]; exact hh
    · intro hh
      have e := hc _ hh
      have : h = q * h * q⁻¹ := by
        have h2 : q⁻¹ * (q * (q * h * q⁻¹) * q⁻¹) * q = q⁻¹ * (q * h * q⁻¹) * q := by rw [e]
        calc h = q⁻¹ * (q * h * q⁻¹) * q := by group
          _ = q⁻¹ * (q * (q * h * q⁻¹) * q⁻¹) * q := h2.symm
          _ = q * h * q⁻¹ := by group
      rw [this]; exact hh
  have hpA : IsPGroup 11 A := IsPGroup.to_sup_of_normal_right' hpq hpz hnorm
  have hAH : A ≤ Hs := by
    refine sup_le ?_ ?_
    · rw [zpowers_le]; exact memH rfl hqz
    · rw [zpowers_le]; exact memH hqz.symm rfl
  -- every element of `A` commutes with every element of `Hs`
  have hAcen : A ≤ centralizer (Hs : Set G) := by
    refine sup_le ?_ ?_
    · rw [zpowers_le, mem_centralizer_iff]
      intro h hh; exact (mem_centralizer_singleton_iff.1 hh.1)
    · rw [zpowers_le, mem_centralizer_iff]
      intro h hh; exact (mem_centralizer_singleton_iff.1 hh.2)
  -- `|A| = 121`
  have hqzA : qz ∉ zpowers q := by
    intro h
    have hle : zpowers qz ≤ zpowers q := by rw [zpowers_le]; exact h
    have heq : zpowers qz = zpowers q :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hoq, hoz])
    exact hqZ (heq ▸ mem_zpowers q)
  have hcardA : Nat.card A = 121 := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card.1 hpA)
    have hlt : zpowers q < A := lt_of_le_of_ne le_sup_left (fun e => hqzA (by
      rw [e]; exact (le_sup_right : zpowers qz ≤ zpowers q ⊔ zpowers qz) (mem_zpowers qz)))
    have h11 : 11 < Nat.card A := by
      have := Subgroup.card_lt_of_lt hlt
      rwa [Nat.card_zpowers, hoq] at this
    have hle : Nat.card A ≤ 242 := le_trans (Subgroup.card_le_of_le hAH) hH242
    rw [hk] at h11 hle ⊢
    rcases k with _ | _ | _ | k
    · norm_num at h11
    · norm_num at h11
    · norm_num
    · exfalso
      have : 11 ^ 3 ≤ 11 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  -- elements of `A` have odd order
  have hAodd : ∀ a ∈ A, a * a = 1 → a = 1 := by
    intro a ha h2
    obtain ⟨n, hn⟩ := hpA ⟨a, ha⟩
    have ho : orderOf (⟨a, ha⟩ : A) ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      apply Subtype.ext; simp [sq, h2])
    have ho2 : orderOf (⟨a, ha⟩ : A) ∣ 11 ^ n := orderOf_dvd_of_pow_eq_one hn
    have h1 : orderOf (⟨a, ha⟩ : A) = 1 := by
      have hcop : Nat.Coprime 2 (11 ^ n) := Nat.Coprime.pow_right _ (by norm_num)
      exact Nat.eq_one_of_dvd_coprimes hcop ho ho2
    rw [orderOf_eq_one_iff] at h1
    exact congrArg Subtype.val h1
  have htH : t ∈ Hs := memH htq htz
  have ht2 : t * t = 1 := by
    have h2 := pow_orderOf_eq_one t
    rw [ht] at h2; rw [← sq]; exact h2
  have htA : t ∉ A := fun h => by
    have := hAodd t h ht2
    rw [this, orderOf_one] at ht; omega
  -- uniqueness of the involution in `Hs`
  have huniq : ∀ s ∈ Hs, s * s = 1 → s ≠ 1 → s = t := by
    intro s hs hs2 hs1
    have hsA : s ∉ A := fun h => hs1 (hAodd s h hs2)
    set A' := A.subgroupOf Hs
    have hidx : A'.index = 2 := by
      have hm := A'.card_mul_index
      have hc : Nat.card A' = 121 := by
        rw [← hcardA]; exact Nat.card_congr (subgroupOfEquivOfLe hAH).toEquiv
      rw [hc] at hm
      have hne : A'.index ≠ 1 := by
        intro h1
        rw [index_eq_one] at h1
        apply htA
        have : (⟨t, htH⟩ : Hs) ∈ A' := by rw [h1]; exact mem_top _
        simpa [A', mem_subgroupOf] using this
      have h0 : A'.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      omega
    have hst : s⁻¹ * t ∈ A := by
      have h := (mul_mem_iff_of_index_two hidx (a := (⟨s, hs⟩ : Hs)⁻¹) (b := ⟨t, htH⟩)).2
      have h' : (⟨s, hs⟩ : Hs)⁻¹ * ⟨t, htH⟩ ∈ A' := h (by
        constructor
        · intro h1
          exfalso; apply hsA
          have := A'.inv_mem h1
          simpa [A', mem_subgroupOf] using this
        · intro h1
          exfalso; apply htA
          simpa [A', mem_subgroupOf] using h1)
      simpa [A', mem_subgroupOf] using h'
    set a := s⁻¹ * t with ha
    have hta : t = s * a := by rw [ha]; group
    have hac : a * s = s * a := (mem_centralizer_iff.1 (hAcen hst) s hs).symm
    have ha2 : a * a = 1 := by
      have : t * t = s * a * (s * a) := by rw [hta]
      rw [ht2] at this
      have e : s * a * (s * a) = s * s * (a * a) := by
        calc s * a * (s * a) = s * (a * s) * a := by group
          _ = s * (s * a) * a := by rw [hac]
          _ = s * s * (a * a) := by group
      rw [e, hs2, one_mul] at this
      exact this.symm
    have : a = 1 := hAodd a hst ha2
    rw [hta, this, mul_one]
  -- `Q` centralises `t`
  apply no_inv_cent_Q ht
  intro g hg
  rw [mem_centralizer_singleton_iff]
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; omega
  obtain ⟨k, hk⟩ := comm_Q (inv_mem hg) hq
  -- `g⁻¹ q g = q qz^k`
  have hconj : g⁻¹ * q * g = q * qz ^ k := by
    calc g⁻¹ * q * g = q * g⁻¹ * qz ^ k * g := by rw [hk]
      _ = q * g⁻¹ * (qz ^ k * g) := by group
      _ = q * g⁻¹ * (g * qz ^ k) := by
        rw [(Commute.pow_left (show Commute qz g from hcen g hg) k).eq]
      _ = q * qz ^ k := by group
  have hgz : g * qz = qz * g := (hcen g hg).symm
  have htzk : t * qz ^ k = qz ^ k * t := (Commute.pow_right (show Commute t qz from htz) k).eq
  have hs : g * t * g⁻¹ ∈ Hs := by
    refine memH ?_ ?_
    · have hc2 : t * (q * qz ^ k) = q * qz ^ k * t := by
        rw [← mul_assoc, htq, mul_assoc, htzk, mul_assoc]
      calc g * t * g⁻¹ * q = g * (t * (g⁻¹ * q * g)) * g⁻¹ := by group
        _ = g * (t * (q * qz ^ k)) * g⁻¹ := by rw [hconj]
        _ = g * (q * qz ^ k * t) * g⁻¹ := by rw [hc2]
        _ = g * ((g⁻¹ * q * g) * t) * g⁻¹ := by rw [hconj]
        _ = q * (g * t * g⁻¹) := by group
    · calc g * t * g⁻¹ * qz = g * t * (g⁻¹ * qz * g) * g⁻¹ := by group
        _ = g * t * qz * g⁻¹ := by
          rw [show g⁻¹ * qz * g = qz by rw [mul_assoc, ← hgz]; group]
        _ = g * qz * t * g⁻¹ := by rw [mul_assoc g t, htz, ← mul_assoc]
        _ = qz * (g * t * g⁻¹) := by rw [hgz]; group
  have hs2 : g * t * g⁻¹ * (g * t * g⁻¹) = 1 := by
    calc g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [ht2]; group
  have hs1 : g * t * g⁻¹ ≠ 1 := by
    intro h; apply ht1
    calc t = g⁻¹ * (g * t * g⁻¹) * g := by group
      _ = 1 := by rw [h]; group
  have := huniq _ hs hs2 hs1
  calc g * t = g * t * g⁻¹ * g := by group
    _ = t * g := by rw [this]


theorem no_inv_comm {q : J} (hq : q ∈ Q11) (hqZ : q ∉ zpowers qz) {t : J} (ht : orderOf t = 2)
    (htq : t * q = q * t) (htz : t * qz = qz * t) : False := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  have hq1 : q ≠ 1 := by rintro rfl; exact hqZ (one_mem _)
  exact no_inv_comm_abs hq qz_mem hqZ (orderOf_of_Q hq hq1) (orderOf_of_Q qz_mem qz_ne_one) hcen
    (fun hg hh => comm_Q hg hh) (card_cent_noncentral hq hqZ).le (fun hs => no_inv_cent_Q hs)
    ht htq htz

theorem card_cent_dvd_abs {G : Type*} [Group G] [Finite G] {q qz : G}
    (hC : Nat.card (centralizer ({q} : Set G)) = 242)
    (hni : ∀ {t : G}, orderOf t = 2 → t * q = q * t → t * qz = qz * t → False) :
    Nat.card (centralizer ({q} : Set G) ⊓ centralizer ({qz} : Set G) : Subgroup G) ∣ 121 := by
  classical
  set Hs : Subgroup G := centralizer ({q} : Set G) ⊓ centralizer ({qz} : Set G)
  have hd : Nat.card Hs ∣ 242 := by
    rw [← hC]; exact Subgroup.card_dvd_of_le inf_le_left
  have hodd : ¬ 2 ∣ Nat.card Hs := by
    intro h2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have ht' : orderOf (t : G) = 2 := by rw [Subgroup.orderOf_coe]; exact ht
    exact hni ht' (mem_centralizer_singleton_iff.1 t.2.1) (mem_centralizer_singleton_iff.1 t.2.2)
  have h242 : (242 : ℕ) = 2 * 121 := by norm_num
  rw [h242] at hd
  exact (Nat.Coprime.dvd_of_dvd_mul_left
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm hd)

/-- `|C(q) ∩ C(qz)|` divides `121` for `q ∈ Q ∖ ⟨qz⟩` -/
theorem card_cent_dvd {q : J} (hq : q ∈ Q11) (hqZ : q ∉ zpowers qz) :
    Nat.card (centralizer ({q} : Set J) ⊓ centralizer ({qz} : Set J) : Subgroup J) ∣ 121 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  exact card_cent_dvd_abs (card_cent_noncentral hq hqZ) (fun ht h1 h2 => no_inv_comm hq hqZ ht h1 h2)

end CFSG.LeanEval.Ore.J4D.C11A
