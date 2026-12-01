module

public import LeanEval.Ore.Sporadic.B.P5A.AutMapMain
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic.Group

/-!
# `C_Q(t) →* Aut E`: surjective with kernel `⟨t⟩` (generic part of P5A, piece A′)
-/

@[expose] public section

namespace CFSG.LeanEval.Ore

open Subgroup

variable {Q : Type*} [Group Q] [Finite Q]

theorem exists_conjAut (t q : Q) (E : Subgroup Q) (ht : orderOf t = 5)
    (hEt : E ≤ centralizer ({t} : Set Q))
    (hZ : ∀ e ∈ E, (∀ x ∈ E, x * e = e * x) → e = 1)
    (hAut : Nat.card (MulAut E) = 2 * Nat.card E)
    (hC : Nat.card (centralizer ({t} : Set Q)) = 10 * Nat.card E)
    (hqC : q ∈ centralizer ({t} : Set Q)) (hqN : q ∈ normalizer (E : Set Q))
    (hout : ¬ ∃ e ∈ E, ∀ x ∈ E, q * x * q⁻¹ = e * x * e⁻¹) :
    ∃ Φ : centralizer ({t} : Set Q) →* MulAut E, Function.Surjective Φ ∧
      (∀ (c : centralizer ({t} : Set Q)) (x : E), ((Φ c x : E) : Q) = c * x * (c : Q)⁻¹) ∧
      ∀ c : centralizer ({t} : Set Q), Φ c = 1 ↔ (c : Q) ∈ zpowers t := by
  classical
  have hEpos : 0 < Nat.card E := Nat.card_pos
  haveI : Finite (MulAut E) := Nat.finite_of_card_ne_zero (by rw [hAut]; omega)
  set C : Subgroup Q := centralizer ({t} : Set Q) with hCdef
  set N : Subgroup Q := C ⊓ normalizer (E : Set Q) with hNdef
  have hcomm : ∀ e ∈ E, t * e = e * t := fun e he => (mem_centralizer_iff.mp (hEt he)) t rfl
  have hEN : E ≤ N := le_inf hEt (le_normalizer_self E)
  have htC : t ∈ C := mem_centralizer_iff.mpr fun h hh => by rw [Set.mem_singleton_iff.mp hh]
  have htN : t ∈ N := mem_inf.mpr ⟨htC, mem_normalizer_of_commute hcomm⟩
  have hqN' : q ∈ N := mem_inf.mpr ⟨hqC, hqN⟩
  let Φ : N →* MulAut E := (conjAutHom E).comp (Subgroup.inclusion (inf_le_right : N ≤ _))
  have hΦ : ∀ (n : N) (x : E), ((Φ n x : E) : Q) = n * x * (n : Q)⁻¹ := fun n x => rfl
  let θ : E →* MulAut E := Φ.comp (Subgroup.inclusion hEN)
  have hθ : ∀ (e x : E), ((θ e x : E) : Q) = e * x * (e : Q)⁻¹ := fun e x => rfl
  have θinj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro e h
    apply Subtype.ext
    apply hZ (e : Q) e.2
    intro x hx
    have h1 := congrArg (fun a : MulAut E => ((a ⟨x, hx⟩ : E) : Q)) h
    simp only [hθ, MulAut.one_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  have hθR : θ.range ≤ Φ.range := by
    rintro _ ⟨e, rfl⟩
    exact ⟨Subgroup.inclusion hEN e, rfl⟩
  have cardθ : Nat.card θ.range = Nat.card E :=
    (Nat.card_congr (MonoidHom.ofInjective θinj).toEquiv).symm
  have hαq : Φ ⟨q, hqN'⟩ ∉ θ.range := by
    rintro ⟨e, he⟩
    apply hout
    refine ⟨(e : Q), e.2, fun x hx => ?_⟩
    have h1 := congrArg (fun a : MulAut E => ((a ⟨x, hx⟩ : E) : Q)) he
    simp only [hθ, hΦ] at h1
    exact h1.symm
  have hd1 : Nat.card θ.range ∣ Nat.card Φ.range := Subgroup.card_dvd_of_le hθR
  have hd2 : Nat.card Φ.range ∣ Nat.card (MulAut E) := Subgroup.card_subgroup_dvd_card _
  have hne : Nat.card Φ.range ≠ Nat.card θ.range := by
    intro h
    have : θ.range = Φ.range :=
      Subgroup.eq_of_le_of_card_ge hθR (le_of_eq h)
    exact hαq (this ▸ ⟨⟨q, hqN'⟩, rfl⟩)
  have hR : Nat.card Φ.range = 2 * Nat.card E := by
    obtain ⟨k, hk⟩ := hd1
    rw [cardθ] at hk
    rw [hAut, hk] at hd2
    have hk2 : k ∣ 2 := by
      have : Nat.card E * k ∣ Nat.card E * 2 := by rwa [mul_comm 2] at hd2
      exact Nat.dvd_of_mul_dvd_mul_left hEpos this
    rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with rfl | rfl
    · exact absurd (by rw [hk, cardθ, mul_one]) hne
    · rw [hk]; ring
  have hRtop : Φ.range = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp (by rw [hR, hAut])
  have hsurj : Function.Surjective Φ := MonoidHom.range_eq_top.mp hRtop
  -- kernel
  have htK : (⟨t, htN⟩ : N) ∈ Φ.ker := by
    rw [MonoidHom.mem_ker]
    ext x
    simp only [hΦ, MulAut.one_apply]
    rw [hcomm x x.2]; group
  have h5 : 5 ∣ Nat.card Φ.ker := by
    have h0 := Subgroup.orderOf_dvd_natCard Φ.ker htK
    have h1 : orderOf (⟨t, htN⟩ : N) = 5 := by rw [← Subgroup.orderOf_coe]; exact ht
    rwa [h1] at h0
  have hNcard : Nat.card N = Nat.card Φ.range * Nat.card Φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
  have hNdvd : Nat.card N ∣ Nat.card C := Subgroup.card_dvd_of_le inf_le_left
  have hK5 : Nat.card Φ.ker = 5 := by
    rw [hNcard, hR, hC] at hNdvd
    have : 2 * Nat.card E * Nat.card Φ.ker ∣ 2 * Nat.card E * 5 := by
      rwa [show 10 * Nat.card E = 2 * Nat.card E * 5 by ring] at hNdvd
    have h1 := Nat.dvd_of_mul_dvd_mul_left (by omega) this
    exact Nat.dvd_antisymm h1 h5
  have hNC : N = C := by
    apply Subgroup.eq_of_le_of_card_ge inf_le_left
    rw [hC, hNcard, hR, hK5]; omega
  have hker : Φ.ker = zpowers (⟨t, htN⟩ : N) := by
    symm
    apply Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr htK)
    rw [Nat.card_zpowers, hK5]
    have : orderOf (⟨t, htN⟩ : N) = 5 := by
      rw [← Subgroup.orderOf_coe]; exact ht
    omega
  refine ⟨Φ.comp (Subgroup.inclusion hNC.ge), ?_, fun c x => rfl, ?_⟩
  · intro α
    obtain ⟨n, hn⟩ := hsurj α
    exact ⟨Subgroup.inclusion hNC.le n, (congrArg Φ (Subtype.ext rfl)).trans hn⟩
  · intro c
    have hcN : (c : Q) ∈ N := hNC.ge c.2
    have h1 : (Φ.comp (Subgroup.inclusion hNC.ge)) c = 1 ↔ (⟨c, hcN⟩ : N) ∈ Φ.ker := by
      rw [MonoidHom.mem_ker]; rfl
    rw [h1, hker, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Subtype.ext (by simpa using hk)⟩

end CFSG.LeanEval.Ore
