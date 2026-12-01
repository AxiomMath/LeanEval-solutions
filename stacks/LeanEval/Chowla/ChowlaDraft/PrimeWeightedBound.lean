import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineCongruenceMobiusBound
import LeanEval.Chowla.ChowlaDraft.PrimeWeightedHyperbolaBound
import LeanEval.Chowla.ChowlaDraft.TwinLargeDivisorBound
import LeanEval.Chowla.ChowlaDraft.TwinParameters

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Prime-weighted Möbius bounds

Uniform power-saving bounds for the von Mangoldt-weighted Möbius sums, deduced from congruence or primitive character bounds, and the resulting large-divisor saving in the twin prime problem.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Fintype F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Prime-weighted Möbius cancellation at the sharp threshold, uniformly before
all nonzero shifts and all short monic multipliers. -/
theorem exists_uniform_primeWeighted_moebius_bound_of_congruence_bound {α : ℝ} (hα1 : α<1)
    (hcongruence : ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C B : F[X], C.Monic → B.Monic →
      ((C.natDegree : ℝ)≤α*n) → 2*B.natDegree≤ n+C.natDegree →
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n)) ∧
      (‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=n},
        if B ∣ C*f.val-h then moebius f.val*moebius ((C*f.val-h) / B) else 0‖ ≤
          K*(Nat.card F : ℝ)^((n : ℝ)-B.natDegree-δ*n))) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C : F[X], C.Monic → (C.natDegree : ℝ)≤α*n →
      ‖∑' f : MonicDegree F n, (vonMangoldt (h+f.val*C) : ℝ)*(moebius f.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-ε)*(n : ℝ)) := by
  obtain ⟨δ,hδ,hcong⟩ := hcongruence
  have hq1 : (1 : ℝ)< Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  refine ⟨δ/2,by positivity,fun h hh => ?_⟩
  obtain ⟨K,hK,n₁,hcong⟩ := hcong (-h) (neg_ne_zero.mpr hh)
  obtain ⟨n₂,habsorb⟩ := eventually_primeWeighted_polynomial_absorption hq1 hδ hK.le
  refine ⟨18*K,by positivity,max (max n₁ n₂) (h.natDegree+1),fun n hn C hC hCn => ?_⟩
  have hn₁ : n₁≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hhn : h.natDegree< n := by have := le_trans (le_max_right _ _) hn; omega
  have ha : h.degree < (C.natDegree+n : ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (show h.natDegree< C.natDegree+n by omega)
  have hCnn : C.natDegree≤ n := by
    have hr := mul_le_mul_of_nonneg_right hα1.le (Nat.cast_nonneg n : (0 : ℝ)≤ n)
    exact_mod_cast (show (C.natDegree : ℝ)≤ n by nlinarith)
  let : ∀ d : ℕ, Fintype (MonicDegree F d) := fun d => Fintype.ofFinite _
  have hsmall (b : ℕ) (hb : 2*b≤ C.natDegree+n) (B : MonicDegree F b) :
      ‖∑' f : MonicDegree F n, if B.val ∣ h+f.val*C then (moebius f.val : ℝ) else 0‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n) := by
    have hh := (hcong n hn₁ C B.val hC B.property.1 hCn (by rw [B.property.2]; omega)).1
    have hc : ‖((∑' f : MonicDegree F n,
        if B.val ∣ C*f.val-(-h) then moebius f.val else 0 : ℤ) : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-B.val.natDegree-δ*n) := by
      simpa only [Int.norm_cast_real] using hh
    simpa only [tsum_fintype,Int.cast_sum,Int.cast_ite,Int.cast_zero,
      sub_neg_eq_add,mul_comm,add_comm,B.property.2] using hc
  have hlarge (b : ℕ) (hb : 2*b≤ C.natDegree+n) (B : MonicDegree F b) :
      ‖∑' f : MonicDegree F n, if B.val ∣ h+f.val*C then
        (moebius ((h+f.val*C)/B.val) : ℝ)*(moebius f.val : ℝ) else 0‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-b-δ*n) := by
    have hh := (hcong n hn₁ C B.val hC B.property.1 hCn (by rw [B.property.2]; omega)).2
    have hc : ‖((∑' f : MonicDegree F n,
        if B.val ∣ C*f.val-(-h) then moebius f.val*moebius ((C*f.val-(-h))/B.val) else 0 : ℤ) : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((n : ℝ)-B.val.natDegree-δ*n) := by
      simpa only [Int.norm_cast_real] using hh
    simpa only [tsum_fintype,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_mul,
      sub_neg_eq_add,mul_comm,add_comm,B.property.2] using hc
  exact (norm_primeWeighted_half_hyperbola_le hC ha hK.le hsmall hlarge).trans (habsorb n hn₂ _ hCnn)

/-- Original prime-weighted API. -/
theorem exists_uniform_primeWeighted_moebius_bound
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p)
    {α : ℝ} (hα : 0≤α) (hα1 : α<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(3+α)/(1-α))^2 < Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C : F[X], C.Monic → (C.natDegree : ℝ)≤α*n →
      ‖∑' f : MonicDegree F n, (vonMangoldt (h+f.val*C) : ℝ)*(moebius f.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-ε)*(n : ℝ)) := by
  exact exists_uniform_primeWeighted_moebius_bound_of_congruence_bound hα1
    (exists_uniform_affine_congruence_moebius_bounds hbound hp hα hα1 hq)

/-- Primitive prime-weighted API with common saving before the shift. -/
theorem exists_uniform_primeWeighted_moebius_bound_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p)
    {α : ℝ} (hα : 0≤α) (hα1 : α<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(3+α)/(1-α))^2 < Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 → ∃ K : ℝ, 0< K ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀≤ n → ∀ C : F[X], C.Monic → (C.natDegree : ℝ)≤α*n →
      ‖∑' f : MonicDegree F n, (vonMangoldt (h+f.val*C) : ℝ)*(moebius f.val : ℝ)‖ ≤
        K*(Nat.card F : ℝ)^((1-ε)*(n : ℝ)) := by
  exact exists_uniform_primeWeighted_moebius_bound_of_congruence_bound hα1
    (exists_uniform_affine_congruence_moebius_bounds_of_primitive hA₀ hbound hp hα hα1 hq)

/-- The original twin-prime large-divisor estimate now needs only the geometric
short-character bound, at the exact first field-size threshold. -/
theorem exists_twinLargeDivisor_saving_of_short_character
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p)
    {ω : ℝ} (hω : 0<ω) (hω1 : ω<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(4/ω-1))^2 < Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinLargeDivisorTerm (1/(2-ω)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  have ht : (2*(p : ℝ)*Real.exp 1*(3+(1-ω))/(1-(1-ω)))^2 < Nat.card F := by
    convert hq using 1
    congr 1
    field_simp [hω.ne']
    ring
  obtain ⟨δ,hδ,hb⟩ := exists_uniform_primeWeighted_moebius_bound hbound hp
    (by linarith : 0≤1-ω) (by linarith : 1-ω<1) ht
  have hden : 0<2-ω := by linarith
  refine ⟨δ*(1/(2-ω))/2,by positivity,fun h hh => ?_⟩
  obtain ⟨K,hK,n₀,hb⟩ := hb h hh
  apply twinLargeDivisorTerm_isBigO_of_primeWeighted (α := 1-ω) (by linarith)
    (one_div_pos.mpr hden) _ hδ hK h n₀ hb
  have he : 1+(1-ω)=2-ω := by ring
  rw [he,mul_one_div_cancel hden.ne']

/-- Primitive version with unchanged cutoff and field-size hypothesis. -/
theorem exists_twinLargeDivisor_saving_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p)
    {ω : ℝ} (hω : 0<ω) (hω1 : ω<1)
    (hq : (2*(p : ℝ)*Real.exp 1*(4/ω-1))^2 < Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinLargeDivisorTerm (1/(2-ω)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  have ht : (2*(p : ℝ)*Real.exp 1*(3+(1-ω))/(1-(1-ω)))^2 < Nat.card F := by
    convert hq using 1
    congr 1
    field_simp [hω.ne']
    ring
  obtain ⟨δ,hδ,hb⟩ := exists_uniform_primeWeighted_moebius_bound_of_primitive hA₀ hbound hp
    (by linarith : 0≤1-ω) (by linarith : 1-ω<1) ht
  have hden : 0<2-ω := by linarith
  refine ⟨δ*(1/(2-ω))/2,by positivity,fun h hh => ?_⟩
  obtain ⟨K,hK,n₀,hb⟩ := hb h hh
  apply twinLargeDivisorTerm_isBigO_of_primeWeighted (α := 1-ω) (by linarith)
    (one_div_pos.mpr hden) _ hδ hK h n₀ hb
  have he : 1+(1-ω)=2-ω := by ring
  rw [he,mul_one_div_cancel hden.ne']

/-- The frozen numerical threshold supplies the large-divisor saving at the fixed
rational split parameter. -/
theorem exists_twinLargeDivisor_saving_of_benchmark_card
    (hbound : QuadraticShortCharacterBound F) (hp : Odd p)
    (hq : (685090 : ℝ)*(p : ℝ)^2 < Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinLargeDivisorTerm (1/(2-twinOmega)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  apply exists_twinLargeDivisor_saving_of_short_character hbound hp twinOmega_pos
    (lt_trans twinOmega_lt_one_div_thirtyTwo (by norm_num))
  have hp0 : (0 : ℝ)< p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh := mul_lt_mul_of_pos_right twinOmega_first_threshold (sq_pos_of_pos hp0)
  calc
    _ = (2*Real.exp 1*(4/twinOmega-1))^2*(p : ℝ)^2 := by ring
    _ < _ := hh.trans hq

/-- Primitive version with unchanged cutoff and field-size hypothesis. -/
theorem exists_twinLargeDivisor_saving_of_benchmark_card_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hbound : PrimitiveQuadraticShortBound F A₀) (hp : Odd p)
    (hq : (685090 : ℝ)*(p : ℝ)^2 < Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinLargeDivisorTerm (1/(2-twinOmega)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  apply exists_twinLargeDivisor_saving_of_primitive hA₀ hbound hp twinOmega_pos
    (lt_trans twinOmega_lt_one_div_thirtyTwo (by norm_num))
  have hp0 : (0 : ℝ)< p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh := mul_lt_mul_of_pos_right twinOmega_first_threshold (sq_pos_of_pos hp0)
  calc
    _ = (2*Real.exp 1*(4/twinOmega-1))^2*(p : ℝ)^2 := by ring
    _ < _ := hh.trans hq

end ChowlaAndTwinPrimeOverFqT
