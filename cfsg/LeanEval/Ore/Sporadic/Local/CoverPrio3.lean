module

public import LeanEval.Ore.Sporadic.Local.CoverPrio

/-!
# L0‴: the priority covering with the two escapes of the B re-plan

`commutatorSet_eq_univ_of_prio'` (tasks/spor-B-replan.md §1) is L0′
(`commutatorSet_eq_univ_of_prio`) with two changes:
* **E1.** All of `H₂` is covered (`hH`), and `C(z) ≤ H₂`. So every `g` whose involution power is
  conjugate to `z` is covered, and `hodd` only sees `g` of odd order or with involution power not
  conjugate to `z`.
* **E2.** Pure odd `p`-elements are covered separately (`hpp`), so `hodd` only sees `g` that are not
  `p`-elements.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem mem_commutatorSet_of_conj' {g c : G} (h : c * g * c⁻¹ ∈ commutatorSet G) :
    g ∈ commutatorSet G := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨c⁻¹ * a * c, c⁻¹ * b * c, ?_⟩
  have : g = c⁻¹ * (c * g * c⁻¹) * c := by group
  rw [this, ← hab]
  simp only [commutatorElement_def]
  group

/-- E1, any power: if some power of `g` is conjugate to `z`, then `g` lies in a conjugate of `C(z)`. -/
theorem mem_commutatorSet_of_pow_conj {H₂ : Subgroup G} {z : G}
    (hz : Subgroup.centralizer {z} ≤ H₂) (hH : ∀ g ∈ H₂, g ∈ commutatorSet G) {g : G} (k : ℕ)
    (hc : IsConj (g ^ k) z) : g ∈ commutatorSet G := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  refine mem_commutatorSet_of_conj' (c := c) (hH _ (hz ?_))
  rw [Subgroup.mem_centralizer_singleton_iff, ← hc, ← conj_pow]
  exact ((Commute.refl (c * g * c⁻¹)).pow_right _).eq

/-- E1: an element whose involution power is conjugate to `z` lies in a conjugate of `C(z)`. -/
theorem mem_commutatorSet_of_inv_power {H₂ : Subgroup G} {z : G}
    (hz : Subgroup.centralizer {z} ≤ H₂) (hH : ∀ g ∈ H₂, g ∈ commutatorSet G) {g : G}
    (hc : IsConj (g ^ (orderOf g / 2)) z) : g ∈ commutatorSet G := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  refine mem_commutatorSet_of_conj' (c := c) (hH _ (hz ?_))
  rw [Subgroup.mem_centralizer_singleton_iff, ← hc, ← conj_pow]
  exact ((Commute.refl (c * g * c⁻¹)).pow_right _).eq

theorem orderOf_conj' (c x : G) : orderOf (c * x * c⁻¹) = orderOf x := by
  rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]

/-- `hpp` for one prime from an old-style (L0′) covering at `p`: a pure `p`-element lies in the
centraliser of its order-`p` power. -/
theorem pp_of_hodd [Finite G] {p : ℕ} (hp : p.Prime) (T : Set G)
    (hT : ∀ s : G, orderOf s = p → ∃ t ∈ T, IsConj t s)
    (hodd : ∀ t ∈ T, orderOf t = p → ∀ g ∈ Subgroup.centralizer {t}, t ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → g ∈ commutatorSet G) :
    ∀ g : G, (∃ k, orderOf g = p ^ k) → g ∈ commutatorSet G := by
  intro g ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero, orderOf_eq_one_iff] at hk
    exact ⟨1, 1, by rw [hk, commutatorElement_one_left]⟩
  have hpd : p ∣ orderOf g := hk ▸ dvd_pow_self p hk0.ne'
  have hs : orderOf (g ^ (orderOf g / p)) = p :=
    orderOf_pow_orderOf_div (hk ▸ (pow_pos hp.pos k).ne') hpd
  obtain ⟨t, htT, htc⟩ := hT _ hs
  obtain ⟨c, hc⟩ := isConj_iff.1 htc
  have ht : orderOf t = p := by rw [← hs, ← hc, orderOf_conj']
  have hpow : (c⁻¹ * g * c) ^ (orderOf g / p) = t := by
    rw [show c⁻¹ * g * c = c⁻¹ * g * c⁻¹⁻¹ by rw [inv_inv], conj_pow, ← hc]; group
  have hord : orderOf (c⁻¹ * g * c) = orderOf g := by
    rw [show c⁻¹ * g * c = c⁻¹ * g * c⁻¹⁻¹ by rw [inv_inv], orderOf_conj']
  refine mem_commutatorSet_of_conj' (c := c⁻¹) ?_
  rw [inv_inv]
  refine hodd t htT ht _ ?_ (Subgroup.mem_zpowers_iff.2 ⟨((orderOf g / p : ℕ) : ℤ), by rw [zpow_natCast, hpow]⟩) ?_
  · rw [Subgroup.mem_centralizer_singleton_iff, ← hpow]
    exact ((Commute.refl (c⁻¹ * g * c)).pow_right _).eq
  · intro q hq _ hqp hqd
    rw [hord, hk] at hqd
    have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
    omega

/-- `⟨a^c⟩ = ⟨a⟩` for `5 ∤ c`: the hooks at `a^c` reduce to `a` -/
theorem pow_reduce5 {a : G} {c : ℕ} (ha : orderOf a = 5) (hc : ¬ 5 ∣ c) {g : G}
    (hg : g ∈ Subgroup.centralizer ({a ^ c} : Set G)) (hgt : a ^ c ∈ Subgroup.zpowers g) :
    g ∈ Subgroup.centralizer ({a} : Set G) ∧ a ∈ Subgroup.zpowers g := by
  have h5 : c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  have hd : (c * c ^ 3) % 5 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; rcases h5 with h | h | h | h <;> rw [h]
  have h5 : a ^ 5 = 1 := ha ▸ pow_orderOf_eq_one a
  have ha' : (a ^ c) ^ (c ^ 3) = a := by
    rw [← pow_mul, ← Nat.mod_add_div (c * c ^ 3) 5, hd, pow_add, pow_mul, h5, one_pow, mul_one, pow_one]
  refine ⟨?_, ha' ▸ Subgroup.pow_mem _ hgt (c ^ 3)⟩
  rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
  have h := ((show Commute g (a ^ c) from hg).pow_right (c ^ 3)).eq
  rw [ha'] at h
  exact h

theorem centralizer_pow_five_eq' {a : G} {c : ℕ} (ha : orderOf a = 5) (hc : ¬ 5 ∣ c) :
    Subgroup.centralizer ({a ^ c} : Set G) = Subgroup.centralizer ({a} : Set G) := by
  have h5 : c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  have hd : (c * c ^ 3) % 5 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; rcases h5 with h | h | h | h <;> rw [h]
  have h5 : a ^ 5 = 1 := ha ▸ pow_orderOf_eq_one a
  have ha' : (a ^ c) ^ (c ^ 3) = a := by
    rw [← pow_mul, ← Nat.mod_add_div (c * c ^ 3) 5, hd, pow_add, pow_mul, h5, one_pow, mul_one, pow_one]
  ext g
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    have h := ((show Commute g (a ^ c) from hg).pow_right (c ^ 3)).eq
    rw [ha'] at h
    exact h
  · intro hg
    exact ((show Commute g a from hg).pow_right c).eq

/-- **L0‴.** -/
theorem commutatorSet_eq_univ_of_prio' [Finite G] (H₂ : Subgroup G) (z : G)
    (hz : Subgroup.centralizer {z} ≤ H₂)
    (hsyl : ∃ P : Sylow 2 G, (P : Subgroup G) ≤ H₂) (hH : ∀ g ∈ H₂, g ∈ commutatorSet G)
    (hpp : ∀ p, p.Prime → p ≠ 2 → ∀ g : G, (∃ k, orderOf g = p ^ k) → g ∈ commutatorSet G)
    (T : ℕ → Set G)
    (hT : ∀ p, p.Prime → p ≠ 2 → ∀ s : G, orderOf s = p → ∃ t ∈ T p, IsConj t s)
    (hodd : ∀ p, p.Prime → p ≠ 2 → ∀ t ∈ T p, orderOf t = p →
      ∀ g ∈ Subgroup.centralizer {t}, t ∈ Subgroup.zpowers g →
        (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → ¬ (∃ k, orderOf g = p ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) z) → g ∈ commutatorSet G) :
    commutatorSet G = Set.univ := by
  refine commutatorSet_eq_univ_of_prio H₂ hsyl (fun g hg _ => hH g hg) T hT ?_
  intro p hp hp2 t ht hto g hg hgt hq
  by_cases hpure : ∃ k, orderOf g = p ^ k
  · exact hpp p hp hp2 g hpure
  by_cases hinv : orderOf g % 2 = 0 ∧ IsConj (g ^ (orderOf g / 2)) z
  · exact mem_commutatorSet_of_inv_power hz hH hinv.2
  · exact hodd p hp hp2 t ht hto g hg hgt hq hpure fun h2 hc => hinv ⟨h2, hc⟩

end CFSG.LeanEval.Ore
