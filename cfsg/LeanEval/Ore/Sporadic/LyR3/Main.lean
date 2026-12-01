module

public import LeanEval.Ore.Sporadic.LyR3.Inputs
public import LeanEval.Ore.Sporadic.Local.CoverPrio

/-!
# Lyons group: `commutatorSet J = univ` from the stage inputs (priority covering L0′)
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem card_J : Nat.card J = 51765179004000000 := by
  rw [← Nat.card_congr (lyEquivJ : CFSG.Blueprint.NativeSporadic.Ly ≃* J).toEquiv]
  exact CFSG.Sporadic.Ly.card_Ly

open CFSG.RankThree.PartOne.LyFive CFSG.RankThree.Native in
theorem order_t5A : orderOf t5A = 5 := by
  refine orderOf_eq_prime lyFiveXJ_pow5 ?_
  intro h
  have h1 : Nat.card (Subgroup.centralizer ({t5A} : Set J)) = Nat.card J := by
    rw [show t5A = 1 from h]; simp [Subgroup.centralizer_eq_top_iff_subset]
  rw [show t5A = lyFiveXJ from rfl, lyFive_card_x, card_J] at h1
  norm_num at h1

open CFSG.RankThree.PartOne.LyFive CFSG.RankThree.Native in
theorem order_t5B : orderOf t5B = 5 := by
  refine orderOf_eq_prime lyFiveYJ_pow5 ?_
  intro h
  have h1 : Nat.card (Subgroup.centralizer ({t5B} : Set J)) = Nat.card J := by
    rw [show t5B = 1 from h]; simp [Subgroup.centralizer_eq_top_iff_subset]
  rw [show t5B = lyFiveVJ 0 * lyFiveVJ 1 from rfl, lyFive_card_y, card_J] at h1
  norm_num at h1

/-- the set of order-`p` class representatives used at stage `p` -/
@[expose] noncomputable def T (p : ℕ) : Set J :=
  if p = 3 then {t3A, t3B} else if p = 5 then {t | ∃ k, 0 < k ∧ k < 5 ∧ (t = t5A ^ k ∨ t = t5B ^ k)}
  else if p = 7 then {t | ∃ k, 0 < k ∧ k < 7 ∧ t = t7 ^ k}
  else if p = 11 then {t | ∃ k, 0 < k ∧ k < 11 ∧ t = t11 ^ k}
  else if p = 31 then {t | ∃ k, 0 < k ∧ k < 31 ∧ t = t31 ^ k}
  else if p = 37 then {t | ∃ k, 0 < k ∧ k < 37 ∧ t = t37 ^ k}
  else if p = 67 then {t | ∃ k, 0 < k ∧ k < 67 ∧ t = t67 ^ k}
  else ∅

/-- stage statements for the powers of a stage representative (generic, with an arbitrary side condition `P`) -/
theorem stage_pow_gen {G : Type*} [Group G] (P : G → Prop) (S : Set G) {p : ℕ} (hp : p.Prime)
    {t : G} (ho : orderOf t = p)
    (h : ∀ g ∈ Subgroup.centralizer ({t} : Set G), t ∈ Subgroup.zpowers g → P g → g ∈ S) {k : ℕ}
    (hk0 : 0 < k) (hkp : k < p) :
    ∀ g ∈ Subgroup.centralizer ({t ^ k} : Set G), t ^ k ∈ Subgroup.zpowers g → P g → g ∈ S := by
  intro g hg hmem hP
  have hcop : Nat.Coprime k p :=
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk0 hkp)))
  obtain ⟨u, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have htu : (t ^ k) ^ u = t := by
    rw [← pow_mul]
    have : t ^ (k * u) = t ^ (k * u % p) := by
      rw [← ho]; exact (pow_mod_orderOf t (k * u)).symm
    rw [this, hu.2, pow_one]
  have htz : t ∈ Subgroup.zpowers (t ^ k) :=
    Subgroup.mem_zpowers_iff.2 ⟨u, by rw [zpow_natCast]; exact htu⟩
  have hmem' : t ∈ Subgroup.zpowers g := by
    have : Subgroup.zpowers (t ^ k) ≤ Subgroup.zpowers g := by
      rw [Subgroup.zpowers_le]; exact hmem
    exact this htz
  have hg' : g ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have hc : Commute (t ^ k) g := hg (t ^ k) (Set.mem_singleton _)
    have h2 := hc.pow_left u
    rw [htu] at h2
    exact h2.eq
  exact h g hg' hmem' hP

theorem stage_pow {p : ℕ} (hp : p.Prime) {t : J} (ho : orderOf t = p) (h : Stage p t) {k : ℕ}
    (hk0 : 0 < k) (hkp : k < p) : Stage p (t ^ k) := by
  intro g hg hmem hodd hsmall
  exact stage_pow_gen (fun g => Odd (orderOf g) ∧ ∀ q, q.Prime → p < q → ¬ q ∣ orderOf g)
    (commutatorSet J) hp ho (fun g hg hm hP => h g hg hm hP.1 hP.2) hk0 hkp g hg hmem
    ⟨hodd, hsmall⟩

set_option maxRecDepth 100000 in
theorem prime_dvd_card {p : ℕ} (hp : p.Prime) (h : p ∣ Nat.card J) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 31 ∨ p = 37 ∨ p = 67 := by
  rw [card_J, show (51765179004000000 : ℕ) =
    2 ^ 8 * 3 ^ 7 * 5 ^ 6 * 7 * 11 * 31 * 37 * 67 by norm_num] at h
  have e : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hd =>
    (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
          · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
            · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
              · exact Or.inl (e 2 Nat.prime_two (hp.dvd_of_dvd_pow h))
              · exact Or.inr (Or.inl (e 3 Nat.prime_three (hp.dvd_of_dvd_pow h)))
            · exact Or.inr (Or.inr (Or.inl (e 5 Nat.prime_five (hp.dvd_of_dvd_pow h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (e 7 (by norm_num) h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 11 (by norm_num) h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 31 (by norm_num) h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 37 (by norm_num) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e 67 (by norm_num) h)))))))

end CFSG.LeanEval.Ore.LyR3
