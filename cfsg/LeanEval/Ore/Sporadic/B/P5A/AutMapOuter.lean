module

public import LeanEval.Ore.Sporadic.B.P5A.AutMapThm
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.NormNum.Prime

/-!
# Outerness from an element of order 14 (piece A′)

Let `E ⊴ C` with trivial centre, `C = C_Q(t)`, `|C| = 10 |E|` with `7 ∥ |E|`, and no element of
order 14 in `E`.  If `q ∈ C` has order 14 and `q⁷` does not centralise `E`, then conjugation by `q`
on `E` is not inner.  (If it were inner by `e`, then `q² ∈ C_C(E)` has order 7, but the Sylow
7-subgroups of `C` lie in `E`.)
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup Pointwise

variable {G : Type*} [Group G] [Finite G]

theorem exists_conj_mem_zpowers_of_order_prime {p : ℕ} [Fact p.Prime] (hp : ¬ p ^ 2 ∣ Nat.card G)
    {a b : G} (ha : orderOf a = p) (hb : orderOf b = p) :
    ∃ c : G, c * a * c⁻¹ ∈ zpowers b := by
  have hpa : IsPGroup p (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
  have hpb : IsPGroup p (zpowers b) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hb, pow_one])
  obtain ⟨P, hP⟩ := hpa.exists_le_sylow
  obtain ⟨R, hR⟩ := hpb.exists_le_sylow
  have hdvd : p ∣ Nat.card G := ha ▸ orderOf_dvd_natCard a
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card G).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have h2 : ¬ 2 ≤ (Nat.card G).factorization p := fun h =>
      hp ((Fact.out : p.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne' |>.mpr h)
    omega
  have hPc : Nat.card P = p := by rw [Sylow.card_eq_multiplicity, hfac, pow_one]
  have hRc : Nat.card R = p := by rw [Sylow.card_eq_multiplicity, hfac, pow_one]
  have hPeq : zpowers a = P := by
    apply Subgroup.eq_of_le_of_card_ge hP
    rw [hPc, Nat.card_zpowers, ha]
  have hReq : zpowers b = R := by
    apply Subgroup.eq_of_le_of_card_ge hR
    rw [hRc, Nat.card_zpowers, hb]
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G P R
  refine ⟨c, ?_⟩
  have hmem : c * a * c⁻¹ ∈ (MulAut.conj c • (P : Subgroup G)) := by
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨a, hP (mem_zpowers a), by simp [MulAut.smul_def]⟩
  rw [← Sylow.coe_subgroup_smul, hc, ← hReq] at hmem
  exact hmem

variable {Q : Type*} [Group Q] [Finite Q]

theorem not_inner_of_order_fourteen (t q : Q) (E : Subgroup Q)
    (hEt : E ≤ centralizer ({t} : Set Q))
    (hEn : ∀ c ∈ centralizer ({t} : Set Q), ∀ x ∈ E, c * x * c⁻¹ ∈ E)
    (hZ : ∀ e ∈ E, (∀ x ∈ E, x * e = e * x) → e = 1)
    (h7 : 7 ∣ Nat.card E) (hE7 : ¬ 49 ∣ Nat.card E)
    (hC : Nat.card (centralizer ({t} : Set Q)) = 10 * Nat.card E)
    (hq : orderOf q = 14) (hqC : q ∈ centralizer ({t} : Set Q))
    (hu : ∃ x ∈ E, q ^ 7 * x ≠ x * q ^ 7) (hno14 : ∀ e ∈ E, orderOf e ≠ 14) :
    ¬ ∃ e ∈ E, ∀ x ∈ E, q * x * q⁻¹ = e * x * e⁻¹ := by
  rintro ⟨e, he, hact⟩
  have hqe : q * e = e * q := by
    have h1 : q * e * q⁻¹ = e := (hact e he).trans (by group)
    exact mul_inv_eq_iff_eq_mul.mp h1
  set d : Q := e⁻¹ * q with hd
  have hdx : ∀ x ∈ E, d * x = x * d := by
    intro x hx
    have h1 := hact x hx
    have h2 : q * x = e * x * e⁻¹ * q := by
      calc q * x = q * x * q⁻¹ * q := by group
        _ = e * x * e⁻¹ * q := by rw [h1]
    rw [hd]
    calc e⁻¹ * q * x = e⁻¹ * (q * x) := by group
      _ = e⁻¹ * (e * x * e⁻¹ * q) := by rw [h2]
      _ = x * (e⁻¹ * q) := by group
  have hcom : Commute e d := by
    rw [hd]; exact ((Commute.refl e).inv_right).mul_right hqe.symm
  have hqed : q = e * d := by rw [hd]; group
  have hpow : ∀ n : ℕ, q ^ n = e ^ n * d ^ n := fun n => by
    conv_lhs => rw [hqed]
    exact hcom.mul_pow n
  have hdn : ∀ (n : ℕ), ∀ x ∈ E, d ^ n * x = x * d ^ n := fun n x hx =>
    ((show Commute d x from hdx x hx).pow_left n)
  -- e ^ 14 = 1
  have he14 : e ^ 14 = 1 := by
    have h1 : q ^ 14 = 1 := hq ▸ pow_orderOf_eq_one q
    rw [hpow] at h1
    have h2 : e ^ 14 = (d ^ 14)⁻¹ := eq_inv_of_mul_eq_one_left h1
    apply hZ _ (pow_mem he 14)
    intro x hx
    rw [h2]
    have := hdn 14 x hx
    -- x * (d^14)⁻¹ = (d^14)⁻¹ * x
    calc x * (d ^ 14)⁻¹ = (d ^ 14)⁻¹ * (d ^ 14 * x) * (d ^ 14)⁻¹ := by group
      _ = (d ^ 14)⁻¹ * (x * d ^ 14) * (d ^ 14)⁻¹ := by rw [this]
      _ = (d ^ 14)⁻¹ * x := by group
  -- e ^ 7 ≠ 1
  have he7 : e ^ 7 ≠ 1 := by
    intro h
    obtain ⟨x, hx, hne⟩ := hu
    apply hne
    rw [hpow, h, one_mul]
    exact hdn 7 x hx
  have he2 : e ^ 2 = 1 := by
    have hdv : orderOf e ∣ 14 := orderOf_dvd_of_pow_eq_one he14
    have h14 := hno14 e he
    have h7' : orderOf e ≠ 7 := fun h => he7 (h ▸ pow_orderOf_eq_one e)
    have h1 : orderOf e ≠ 1 := fun h => he7 (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have : orderOf e = 2 := by
      have hdiv : ∀ n : ℕ, n ∣ 14 → n = 1 ∨ n = 2 ∨ n = 7 ∨ n = 14 := by
        intro n hn
        have : n ≤ 14 := Nat.le_of_dvd (by norm_num) hn
        interval_cases n <;> omega
      rcases hdiv _ hdv with h | h | h | h
      · exact absurd h h1
      · exact h
      · exact absurd h h7'
      · exact absurd h h14
    exact this ▸ pow_orderOf_eq_one e
  -- g = q ^ 2 has order 7 and centralises E
  set g : Q := q ^ 2 with hg
  have hgo : orderOf g = 7 := by
    have h0 := orderOf_pow_of_dvd (x := q) (n := 2) (by norm_num) (by rw [hq]; norm_num)
    rw [hq] at h0
    simpa [hg] using h0
  have hgx : ∀ x ∈ E, g * x = x * g := by
    intro x hx
    have h2 : g = d ^ 2 := by
      have := hpow 2
      rw [he2, one_mul] at this
      exact this
    rw [h2]; exact hdn 2 x hx
  have hgC : g ∈ centralizer ({t} : Set Q) := pow_mem hqC 2
  -- a Sylow 7-subgroup argument in `C`
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨p, hp⟩ := exists_prime_orderOf_dvd_card' (G := E) 7 h7
  have hpC : (p : Q) ∈ centralizer ({t} : Set Q) := hEt p.2
  have hno49 : ¬ 7 ^ 2 ∣ Nat.card (centralizer ({t} : Set Q)) := by
    rw [hC]
    intro h
    exact hE7 (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 49 10) (by simpa [mul_comm] using h))
  obtain ⟨c, hc⟩ := exists_conj_mem_zpowers_of_order_prime (G := centralizer ({t} : Set Q))
    hno49 (a := ⟨p, hpC⟩) (b := ⟨g, hgC⟩)
    (by rw [← Subgroup.orderOf_coe]; simpa using hp)
    (by rw [← Subgroup.orderOf_coe]; exact hgo)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hc
  have hkQ : g ^ k = (c : Q) * p * (c : Q)⁻¹ := by
    simpa using congrArg Subtype.val hk
  have hkE : g ^ k ∈ E := hkQ ▸ hEn c c.2 p p.2
  have hk1 : g ^ k = 1 := by
    apply hZ _ hkE
    intro x hx
    exact ((show Commute g x from hgx x hx).zpow_left k).symm
  rw [hkQ] at hk1
  have hp1 : (p : Q) = 1 := by
    have : (c : Q) * p = c := mul_inv_eq_one.mp hk1
    exact mul_left_cancel (this.trans (mul_one (c : Q)).symm)
  have : orderOf (p : Q) = 7 := by rw [Subgroup.orderOf_coe]; exact hp
  rw [hp1, orderOf_one] at this
  omega

end CFSG.LeanEval.Ore
