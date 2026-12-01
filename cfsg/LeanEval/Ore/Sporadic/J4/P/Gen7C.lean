module

public import LeanEval.Ore.Sporadic.J4.P.Gen7B

/-!
# Generic `p = 7`: every element of `C(t)` (`|C(t)| = 840`) with `t ∈ ⟨g⟩` and order prime to 3, 5
is a commutator, given the four classes of witnesses
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open Subgroup CFSG.LeanEval.Ore

variable {G : Type*} [Group G] [Finite G] {t n r s : G}

section
variable (ht7 : t ^ 7 = 1) (hn : n * t * n⁻¹ = t ^ 2) (hrt : t * r = r * t) (hst : t * s = s * t)
  (hr4 : r ^ 4 = 1) (hr2 : r ^ 2 ≠ 1) (hs : s * s = 1) (hsr : s * r = r ^ 3 * s)
  (hW : ∀ a : ℕ, 1 ≤ a → a ≤ 3 → t ^ a * (r * r) ∈ commutatorSet G ∧ t ^ a * r ∈ commutatorSet G ∧
    t ^ a * s ∈ commutatorSet G ∧ t ^ a * (s * r) ∈ commutatorSet G)
include ht7 hn hrt hst hr4 hr2 hs hsr hW

theorem five_classes (a : ℕ) (ha1 : 1 ≤ a) (ha6 : a ≤ 6) :
    t ^ a ∈ commutatorSet G ∧ t ^ a * (r * r) ∈ commutatorSet G ∧ t ^ a * r ∈ commutatorSet G ∧
      t ^ a * s ∈ commutatorSet G ∧ t ^ a * (s * r) ∈ commutatorSet G := by
  refine ⟨tpow_mem_of_conj hn, ?_⟩
  by_cases h3 : a ≤ 3
  · exact hW a ha1 h3
  · have hb : (7 - a) ≤ 3 := by omega
    obtain ⟨w1, w2, w3, w4⟩ := hW (7 - a) (by omega) hb
    exact class_inv (b := 7 - a) (by omega) ht7 hrt hst hr4 hs hsr w1 w2 w3 w4

theorem tD8_mem (a : ℕ) (ha1 : 1 ≤ a) (ha6 : a ≤ 6) (i j : ℕ) (hi : i < 4) (hj : j < 2) :
    t ^ a * (s ^ j * r ^ i) ∈ commutatorSet G := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := five_classes ht7 hn hrt hst hr4 hr2 hs hsr hW a ha1 ha6
  have cr : Commute r (t ^ a) := ((Commute.pow_left (show Commute t r from hrt) a).symm)
  have cs' : Commute s (t ^ a) := ((Commute.pow_left (show Commute t s from hst) a).symm)
  have rs3 : r * s = s * r ^ 3 := rs_comm hr4 hr2 hs hsr
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hr3 : r⁻¹ = r ^ 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']; exact hr4
  -- conjugation by `s` and by `r` commutes with `t^a`
  have conj_s : ∀ q : G, s * (t ^ a * q) * s⁻¹ = t ^ a * (s * q * s⁻¹) := fun q => by
    calc s * (t ^ a * q) * s⁻¹ = (s * t ^ a) * q * s⁻¹ := by group
      _ = (t ^ a * s) * q * s⁻¹ := by rw [cs'.eq]
      _ = t ^ a * (s * q * s⁻¹) := by group
  have conj_r : ∀ q : G, r * (t ^ a * q) * r⁻¹ = t ^ a * (r * q * r⁻¹) := fun q => by
    calc r * (t ^ a * q) * r⁻¹ = (r * t ^ a) * q * r⁻¹ := by group
      _ = (t ^ a * r) * q * r⁻¹ := by rw [cr.eq]
      _ = t ^ a * (r * q * r⁻¹) := by group
  interval_cases j <;> interval_cases i
  · simpa using c0
  · simpa using c2
  · simpa [pow_two] using c1
  · -- `r^3 = s r s⁻¹`
    have := conj_mem_commutatorSet c2 s
    rw [conj_s, hsinv] at this
    have e : s * r * s = r ^ 3 := by rw [hsr, mul_assoc, hs, mul_one]
    rw [e] at this
    simpa using this
  · simpa using c3
  · simpa using c4
  · -- `s r^2 = r s r⁻¹`
    have := conj_mem_commutatorSet c3 r
    rw [conj_r] at this
    have e : r * s * r⁻¹ = s * r ^ 2 := by
      calc r * s * r⁻¹ = s * r ^ 3 * r⁻¹ := by rw [rs3]
        _ = s * r ^ 2 := by group
    rw [e] at this
    simpa using this
  · -- `s r^3 = r (s r) r⁻¹`
    have := conj_mem_commutatorSet c4 r
    rw [conj_r] at this
    have e : r * (s * r) * r⁻¹ = s * r ^ 3 := by
      calc r * (s * r) * r⁻¹ = r * s := by group
        _ = s * r ^ 3 := rs3
    rw [e] at this
    simpa using this

theorem cent_comm_7 (ht : orderOf t = 7) (hC : Nat.card (centralizer ({t} : Set G)) = 840) :
    ∀ g ∈ centralizer ({t} : Set G), t ∈ zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 7 → ¬ q ∣ orderOf g) → g ∈ commutatorSet G := by
  intro g hg htg hodd
  have ht7 : t ^ 7 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  -- the order of `g`
  have hdvd : orderOf g ∣ 840 := by
    have h1 := orderOf_dvd_natCard (⟨g, hg⟩ : centralizer ({t} : Set G))
    rw [Subgroup.orderOf_mk, hC] at h1
    exact h1
  have h7 : 7 ∣ orderOf g := ht ▸ orderOf_dvd_of_mem_zpowers htg
  have hN : orderOf g = 7 ∨ orderOf g = 14 ∨ orderOf g = 28 ∨ orderOf g = 56 := by
    have h3 := hodd 3 (by norm_num) (by norm_num) (by norm_num)
    have h5 := hodd 5 (by norm_num) (by norm_num) (by norm_num)
    have hm : orderOf g ∈ Nat.divisors 840 := Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
    have key : ∀ d ∈ Nat.divisors 840, 7 ∣ d → ¬ 3 ∣ d → ¬ 5 ∣ d →
        d = 7 ∨ d = 14 ∨ d = 28 ∨ d = 56 := by decide +kernel
    exact key _ hm h7 h3 h5
  obtain ⟨a, ha1, ha6, h, h8, hcomm, hgeq⟩ := decomp7 ht htg hN
  have hhC : h ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 hcomm
  -- `R ≤ C(t)`
  have hRC : D8sub hr4 hr2 hs hsr ≤ centralizer ({t} : Set G) := D8sub_le_cent hr4 hr2 hs hsr hrt hst
  obtain ⟨x, hxC, hxR⟩ := sylow_conj_in hRC (by rw [card_D8sub]; norm_num) hC hhC h8
  have hxt : x * t = t * x := mem_centralizer_singleton_iff.1 hxC
  obtain ⟨i, j, hi, hj, hxh⟩ := hxR
  have hcomm_a : x * t ^ a = t ^ a * x := (Commute.pow_right (show Commute x t from hxt) a).eq
  have hg' : x * g * x⁻¹ = t ^ a * (s ^ j * r ^ i) := by
    rw [← hxh, hgeq]
    calc x * (t ^ a * h) * x⁻¹ = (x * t ^ a) * h * x⁻¹ := by group
      _ = t ^ a * (x * h * x⁻¹) := by rw [hcomm_a]; group
  have hmem := tD8_mem ht7 hn hrt hst hr4 hr2 hs hsr hW a ha1 ha6 i j hi hj
  have := conj_mem_commutatorSet hmem x⁻¹
  rw [← hg'] at this
  simpa [mul_assoc] using this

end

end CFSG.LeanEval.Ore.J4P
