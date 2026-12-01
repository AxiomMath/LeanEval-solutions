module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.SzDecomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.SzBasic
public import CFSG.LieType.Ree.SuzukiSplitTorusCentralizers

/-!
# Suzuki groups: bounded `q`-power width (helper for `pw-lie-sr`)

`Sz = U · U^W · U · U^W · U` (`sr_decomp`). A torus element `D(l)` of order prime to `q` acts on
`U = {S(u,v)}` by `S(u,v) ↦ S(l⁻¹ u, l⁻¹^{θ+1} v)`; as `gcd(θ+1, |K|-1) = 1` it is fixed-point free
as soon as `l ≠ 1`, so `fpf_surj` writes every element of `U` as a commutator `a t a⁻¹ t⁻¹` (width 2).
-/

public noncomputable section

namespace NikolovSegal.PowerWidth

open CFSG.Blueprint CFSG.LieType.Ree NikolovSegal.Quasisimple.LargeField.SR

variable {a : ℕ} {K : Type} [Field K] [Finite K]

theorem suzukiD_pow (l : Kˣ) (n : ℕ) : suzukiDElt a K l ^ n = suzukiDElt a K (l ^ n) := by
  induction n with
  | zero => simp [suzukiDElt_one]
  | succ n ih => rw [pow_succ, ih, suzukiDElt_mul, pow_succ]

theorem suzuki_coprime (a : ℕ) :
    Nat.Coprime (2 ^ (a + 1) + 1) (2 ^ (2 * a + 1) - 1) := by
  set θ' := 2 ^ (a + 1) - 1 with hθ'
  set Q := 2 ^ (2 * a + 1) with hQ
  have hθ1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hsq : (2 ^ (a + 1)) * (2 ^ (a + 1)) = 2 * Q := by
    rw [hQ, ← pow_add, ← Nat.pow_succ']
    congr 1; omega
  have h2 : (θ' + 2) * θ' = 2 * (Q - 1) + 1 := by
    have e : 2 ^ (a + 1) = θ' + 1 := by omega
    rw [e] at hsq
    have : (θ' + 2) * θ' = (θ' + 1) * (θ' + 1) - 1 := by
      have : (θ' + 1) * (θ' + 1) = (θ' + 2) * θ' + 1 := by ring
      omega
    omega
  have h3 : 2 ^ (a + 1) + 1 = θ' + 2 := by omega
  rw [h3]
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (θ' + 2) (Q - 1) with hd
  have d1 : d ∣ θ' + 2 := Nat.gcd_dvd_left _ _
  have d2 : d ∣ Q - 1 := Nat.gcd_dvd_right _ _
  have d3 : d ∣ 2 * (Q - 1) + 1 := h2 ▸ Dvd.dvd.mul_right d1 _
  have d4 : d ∣ 2 * (Q - 1) := Dvd.dvd.mul_left d2 2
  have := (Nat.dvd_add_right d4).1 d3
  exact Nat.dvd_one.1 this

theorem suzuki_pow_ne_one (hK : Nat.card K = 2 ^ (2 * a + 1)) (l : Kˣ) (hl : l ≠ 1) :
    l ^ (2 ^ (a + 1) + 1) ≠ 1 := by
  intro h
  letI : Fintype K := Fintype.ofFinite K
  have h1 : orderOf l ∣ 2 ^ (a + 1) + 1 := orderOf_dvd_of_pow_eq_one h
  have h2 : orderOf l ∣ 2 ^ (2 * a + 1) - 1 := by
    have : orderOf l ∣ Nat.card Kˣ := orderOf_dvd_natCard l
    rwa [Nat.card_units, hK] at this
  have h3 := Nat.dvd_gcd h1 h2
  rw [(suzuki_coprime a).gcd_eq_one] at h3
  exact hl (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3))

theorem suzuki_S_isPowProd_odd {q : ℕ} (hK : Nat.card K = 2 ^ (2 * a + 1)) (hq : ¬ 2 ∣ q) (u v : K) :
    IsPowProd q 1 (suzukiSElt a K u v) := by
  refine isPowProd_one_of_pow_prime_pow (a := 2) Nat.prime_two hq ?_
  have h2 : ∀ x : K, x + x = 0 := fun x => by linear_combination x * sr_two hK
  have e1 : suzukiSElt a K u v ^ 2 = suzukiSElt a K 0 (u ^ 2 ^ (a + 1) * u) := by
    rw [pow_two, suzukiSElt_mul hK, h2 u, h2 v, zero_add]
  have e2 : suzukiSElt a K 0 (u ^ 2 ^ (a + 1) * u) ^ 2 = 1 := by
    rw [pow_two, suzukiSElt_mul hK, add_zero, h2, ← suzukiSElt_zero_zero hK (a := a) (K := K)]
    simp
  rw [show 2 ^ 2 = 2 * 2 from rfl, pow_mul, e1, e2]

theorem suzuki_S_isPowProd_two {q : ℕ} (hq : 0 < q) (hq2 : 2 ∣ q) :
    ∃ K₀ : ℕ, ∀ (a : ℕ) (K : Type) [Field K] [Finite K], Nat.card K = 2 ^ (2 * a + 1) →
      K₀ < Nat.card K → ∀ u v : K, IsPowProd q 2 (suzukiSElt a K u v) := by
  obtain ⟨K₁, hK₁⟩ := exists_coprime_dvd_large q 1 hq
  refine ⟨K₁, fun a K _ _ hK hKc u v => ?_⟩
  obtain ⟨e, hedvd, hecop, he1⟩ := hK₁ 2 (2 * a + 1) Nat.prime_two hq2 (by rw [← hK]; exact hKc)
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card Kˣ = 2 ^ (2 * a + 1) - 1 := by rw [Nat.card_units, hK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hog : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨m, hm⟩ : e ∣ Nat.card Kˣ := hcard ▸ hedvd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; have := Nat.card_pos (α := Kˣ); omega
    · exact h
  set lam : Kˣ := g ^ m with hlam
  have hol : orderOf lam = e := by
    rw [hlam, orderOf_pow_of_dvd hm0.ne' (by rw [hog, hm]; exact Dvd.intro_left _ rfl), hog, hm]
    rw [Nat.mul_div_cancel _ hm0]
  have hlam1 : lam⁻¹ ≠ 1 := by
    intro h
    have : lam = 1 := inv_eq_one.1 h
    rw [this, orderOf_one] at hol
    omega
  have hlamK : lam ^ e = 1 := by rw [← hol]; exact pow_orderOf_eq_one lam
  set t : suzukiGroup a K := suzukiDElt a K lam with ht
  have hord : Nat.Coprime (orderOf t) q := by
    refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one ?_) hecop
    rw [ht, suzukiD_pow, hlamK, suzukiDElt_one]
  have hfin := finite_suzukiGroup (a := a) (K := K) hK
  have key := isPowProd_two_of_fpf (q := q) (suzukiU a K) t hord
    (fun v hv => by
      obtain ⟨u', w', rfl⟩ := (mem_suzukiU_iff hK).1 hv
      rw [ht, suzukiDElt_conj' hK]
      exact suzukiSElt_mem_suzukiU a K _ _)
    (fun v hv hcomm => by
      obtain ⟨u', w', rfl⟩ := (mem_suzukiU_iff hK).1 hv
      have h1 : t * suzukiSElt a K u' w' * t⁻¹ = suzukiSElt a K u' w' := by
        rw [hcomm]; group
      rw [ht, suzukiDElt_conj' hK, suzukiSElt_inj] at h1
      obtain ⟨hu, hw⟩ := h1
      have hu0 : u' = 0 := by
        by_contra hne
        apply hlam1
        apply Units.ext
        have := mul_right_cancel₀ hne (hu.trans (one_mul u').symm)
        simpa using this
      have hw0 : w' = 0 := by
        by_contra hne
        apply suzuki_pow_ne_one hK lam⁻¹ hlam1
        apply Units.ext
        have := mul_right_cancel₀ hne (hw.trans (one_mul w').symm)
        simpa using this
      rw [hu0, hw0, suzukiSElt_zero_zero hK])
    (suzukiSElt_mem_suzukiU a K u v)
  exact key

theorem suzuki_powWidth (q : ℕ) (hq : 0 < q) :
    ∃ N K₀ : ℕ, ∀ (a : ℕ) (K : Type) [Field K] [Finite K], Nat.card K = 2 ^ (2 * a + 1) →
      K₀ < Nat.card K → PowWidthLE (suzukiGroup a K) q N := by
  by_cases hq2 : 2 ∣ q
  · obtain ⟨K₀, hK₀⟩ := suzuki_S_isPowProd_two hq hq2
    refine ⟨2 + 2 + 2 + 2 + 2, K₀, fun a K _ _ hK hKc g => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := sr_decomp hK g
    have hS := hK₀ a K hK hKc
    exact (((((hS _ _).mul ((hS _ _).conj _)).mul (hS _ _)).mul ((hS _ _).conj _)).mul (hS _ _))
  · refine ⟨1 + 1 + 1 + 1 + 1, 0, fun a K _ _ hK _ g => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := sr_decomp hK g
    have hS := fun u v => suzuki_S_isPowProd_odd (q := q) hK hq2 u v
    exact (((((hS _ _).mul ((hS _ _).conj _)).mul (hS _ _)).mul ((hS _ _).conj _)).mul (hS _ _))

end NikolovSegal.PowerWidth
