import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionBound
import LeanEval.Chowla.ChowlaDraft.TwinDivisorAsymptotics
import LeanEval.Chowla.ChowlaDraft.TwinNoncoprimeBound
import LeanEval.Chowla.ChowlaDraft.TwinParameters

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Small-divisor range in the twin-prime problem

From a uniform squarefree progression estimate (Möbius-weighted coprime error) to a power saving for the small-divisor part of the twin divisor sum at the benchmark cutoff, in original and primitive input forms.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- Only squarefree moduli contribute to the Möbius-weighted coprime error. -/
theorem norm_twinCoprimeDegree_le {d k : ℕ} (hk : k≤ d) (h : F[X])
    {C δ : ℝ} (hC : 0≤ C)
    (hb : ∀ M : MonicDegree F k, Squarefree M.val → IsCoprime M.val h →
      ‖twinDivisorProgressionError d h M.val‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*((d-k : ℕ) : ℝ))) :
    ‖(k : ℝ)*∑' M : MonicDegree F k, (moebius M.val : ℝ)*
      (if IsCoprime M.val h then twinDivisorProgressionError d h M.val else 0)‖ ≤
      (k : ℝ)*C*(Nat.card F : ℝ)^((d : ℝ)-δ*((d-k : ℕ) : ℝ)) := by
  let : Fintype (MonicDegree F k) := Fintype.ofFinite _
  have hq0 : (0 : ℝ)< Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  have hterm (M : MonicDegree F k) :
      ‖(moebius M.val : ℝ)*(if IsCoprime M.val h then twinDivisorProgressionError d h M.val else 0)‖ ≤
      C*(Nat.card F : ℝ)^((1-δ)*((d-k : ℕ) : ℝ)) := by
    by_cases hcop : IsCoprime M.val h
    · rw [ite_eq_left hcop]
      by_cases hs : Squarefree M.val
      · rw [norm_mul]
        have hμ : ‖(moebius M.val : ℝ)‖≤1 := by
          simpa only [Int.norm_cast_real] using Submission.ChowlaAndTwinPrimeOverFqT.norm_moebius_le_one M.val
        exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (by simpa using hb M hs hcop)
      · rw [moebius_of_not_squarefree hs,Int.cast_zero,zero_mul,norm_zero]
        positivity
    · rw [ite_eq_right hcop,mul_zero,norm_zero]
      positivity
  rw [norm_mul,Real.norm_natCast]
  have hinner :
      ‖∑' M : MonicDegree F k, (moebius M.val : ℝ)*
        (if IsCoprime M.val h then twinDivisorProgressionError d h M.val else 0)‖ ≤
      C*(Nat.card F : ℝ)^((d : ℝ)-δ*((d-k : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ _M : MonicDegree F k, C*(Nat.card F : ℝ)^((1-δ)*((d-k : ℕ) : ℝ)) := by
        rw [tsum_fintype]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun M _ => hterm M))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [← Nat.card_eq_fintype_card,card_monic_natDegree,Nat.cast_pow,
          ← Real.rpow_natCast (Nat.card F : ℝ) k,mul_left_comm,← Real.rpow_add hq0,
          Nat.cast_sub hk]
        congr 2
        ring
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg k)

/-- Summing the coprime error over a linear cutoff has only a quadratic degree loss. -/
theorem norm_twinCoprimeError_le {κ δ C : ℝ} (hκ : 0≤κ) (hκ1 : κ≤1)
    (hδ : 0≤δ) (hC : 0≤ C) (h : F[X]) (d : ℕ)
    (hb : ∀ k≤⌊κ*(d : ℝ)⌋₊, ∀ M : MonicDegree F k,
      Squarefree M.val → IsCoprime M.val h →
      ‖twinDivisorProgressionError d h M.val‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*((d-k : ℕ) : ℝ))) :
    ‖twinCoprimeError d h ⌊κ*(d : ℝ)⌋₊‖ ≤
      ((d+1 : ℕ) : ℝ)^2*(C*(Nat.card F : ℝ)^((1-δ*(1-κ))*(d : ℝ))) := by
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  have hKd : ⌊κ*(d : ℝ)⌋₊≤ d := nat_floor_mul_le_self hκ hκ1 d
  let E := C*(Nat.card F : ℝ)^((1-δ*(1-κ))*(d : ℝ))
  have hE : 0≤ E := by dsimp [E]; positivity
  have hterm (k : ℕ) (hk : k∈Finset.range (⌊κ*(d : ℝ)⌋₊+1)) :
      ‖(k : ℝ)*∑' M : MonicDegree F k, (moebius M.val : ℝ)*
        (if IsCoprime M.val h then twinDivisorProgressionError d h M.val else 0)‖ ≤
      ((d+1 : ℕ) : ℝ)*E := by
    have hkK : k≤⌊κ*(d : ℝ)⌋₊ := by have := Finset.mem_range.mp hk; omega
    have hkd : k≤ d := hkK.trans hKd
    have hkR : (k : ℝ)≤κ*d := (Nat.cast_le.mpr hkK).trans
      (Nat.floor_le (mul_nonneg hκ (Nat.cast_nonneg d)))
    have hpow : (Nat.card F : ℝ)^((d : ℝ)-δ*((d-k : ℕ) : ℝ)) ≤
        (Nat.card F : ℝ)^((1-δ*(1-κ))*(d : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hq
      rw [Nat.cast_sub hkd]
      nlinarith [mul_le_mul_of_nonneg_left hkR hδ]
    calc
      _ ≤ (k : ℝ)*C*(Nat.card F : ℝ)^((d : ℝ)-δ*((d-k : ℕ) : ℝ)) :=
        norm_twinCoprimeDegree_le hkd h hC (hb k hkK)
      _ ≤ (k : ℝ)*E := by
        dsimp [E]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg k) hC)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show k≤ d+1 by omega)) hE
  unfold twinCoprimeError
  calc
    _ ≤ ∑ _k ∈ Finset.range (⌊κ*(d : ℝ)⌋₊+1), ((d+1 : ℕ) : ℝ)*E :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ((d+1 : ℕ) : ℝ)^2*E := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hc : ((⌊κ*(d : ℝ)⌋₊+1 : ℕ) : ℝ)≤((d+1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hKd 1
      have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg (d+1)) hE)
      nlinarith

/-- Below the twin cutoff, the quotient degree is uniformly long and lies in the
range of the progression theorem. -/
theorem twin_small_cutoff_degree_bounds {ω κ : ℝ} (hω : ω<1) (hκ : 0≤κ)
    (hκ1 : κ<1) (hratio : (2-ω)*κ≤1) {d k : ℕ} (hk : k≤⌊κ*(d : ℝ)⌋₊) :
    k≤ d ∧ (1-κ)*(d : ℝ)≤((d-k : ℕ) : ℝ) ∧
      (1-ω)*(k : ℝ)≤((d-k : ℕ) : ℝ) := by
  have hkd : k≤ d := hk.trans (nat_floor_mul_le_self hκ hκ1.le d)
  have hkR : (k : ℝ)≤κ*d := (Nat.cast_le.mpr hk).trans
    (Nat.floor_le (mul_nonneg hκ (Nat.cast_nonneg d)))
  refine ⟨hkd,?_,?_⟩ <;> rw [Nat.cast_sub hkd]
  · nlinarith
  · have hm := mul_le_mul_of_nonneg_left hkR (by linarith : 0≤2-ω)
    have hr := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg d)
    nlinarith

/-- Any uniform squarefree progression estimate yields a coprime small-divisor
saving; the shift enters only the eventual degree threshold. -/
theorem twinCoprimeError_isBigO_of_primeProgression {ω κ δ C : ℝ}
    (hω : ω<1) (hκ : 0≤κ) (hκ1 : κ<1) (hratio : (2-ω)*κ≤1)
    (hδ : 0<δ) (hC : 0< C) (n₀ : ℕ)
    (hb : ∀ n : ℕ, n₀≤ n → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      a.degree<(M.natDegree+n : ℕ) → (1-ω)*(M.natDegree : ℝ)≤ n →
      ‖primeProgressionVonMangoldtSum M a n-
        (Nat.card F : ℝ)^(M.natDegree+n)/(polynomialTotient M : ℝ)‖ ≤
        C*(Nat.card F : ℝ)^((1-δ)*(n : ℝ))) (h : F[X]) :
    (fun d : ℕ => twinCoprimeError d h ⌊κ*(d : ℝ)⌋₊) =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δ*(1-κ)/2)*(d : ℝ))) := by
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := zero_lt_one.trans hq
  have hκgap : 0<1-κ := by linarith
  obtain ⟨d₀,hd₀⟩ := exists_nat_ge ((n₀ : ℝ)/(1-κ))
  have hpoly : (fun d : ℕ => twinCoprimeError d h ⌊κ*(d : ℝ)⌋₊) =O[atTop]
      (fun d : ℕ => (d : ℝ)^2*(Nat.card F : ℝ)^((1-δ*(1-κ))*(d : ℝ))) := by
    apply IsBigO.of_bound (4*C)
    filter_upwards [eventually_ge_atTop (max d₀ (h.natDegree+1))] with d hd
    have hd0 : d₀≤ d := (le_max_left _ _).trans hd
    have hhd : h.natDegree< d := by have := (le_max_right _ _).trans hd; omega
    have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
    have hlong : (n₀ : ℝ)≤(1-κ)*d := by
      have hdR : (d₀ : ℝ)≤ d := by exact_mod_cast hd0
      have he := (div_le_iff₀ hκgap).mp (hd₀.trans hdR)
      nlinarith
    have herr (k : ℕ) (hk : k≤⌊κ*(d : ℝ)⌋₊) (M : MonicDegree F k)
        (hs : Squarefree M.val) (hcop : IsCoprime M.val h) :
        ‖twinDivisorProgressionError d h M.val‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*((d-k : ℕ) : ℝ)) := by
      obtain ⟨hkd,hlen,hkratio⟩ := twin_small_cutoff_degree_bounds hω hκ hκ1 hratio hk
      have hn : n₀≤ d-k := by exact_mod_cast hlong.trans hlen
      have he : M.val.natDegree+(d-k)=d := by rw [M.prop.2]; omega
      have hadeg : h.degree<(M.val.natDegree+(d-k) : ℕ) := by
        rw [he]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hhd)
      have hratio' : (1-ω)*(M.val.natDegree : ℝ)≤((d-k : ℕ) : ℝ) := by
        simpa only [M.prop.2] using hkratio
      have hh := hb (d-k) hn M.val h M.prop.1 hs hcop.symm hadeg hratio'
      rw [he] at hh
      unfold twinDivisorProgressionError twinDivisorProgression
      rw [ite_eq_left hcop,M.prop.2]
      exact hh
    have he := norm_twinCoprimeError_le hκ hκ1.le hδ.le hC.le h d herr
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq0.le _))]
    have hsquare : ((d+1 : ℕ) : ℝ)^2≤4*(d : ℝ)^2 := by
      push_cast
      nlinarith [sq_nonneg ((d : ℝ)-1)]
    calc
      _ ≤ ((d+1 : ℕ) : ℝ)^2*(C*(Nat.card F : ℝ)^((1-δ*(1-κ))*(d : ℝ))) := he
      _ ≤ 4*(d : ℝ)^2*(C*(Nat.card F : ℝ)^((1-δ*(1-κ))*(d : ℝ))) :=
        mul_le_mul_of_nonneg_right hsquare (by positivity)
      _ = _ := by ring
  exact hpoly.trans (isLittleO_nat_pow_mul_rpow hq
    (by nlinarith [mul_pos hδ hκgap] : 1-δ*(1-κ)<1-δ*(1-κ)/2) 2).isBigO

variable [Fintype F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The exact small-divisor estimate at the second field-size threshold, retaining
both deep analytic inputs and choosing the saving before every nonzero shift. -/
theorem exists_twinSmallDivisor_saving_of_progression_bound {ω : ℝ}
    (hω32 : ω<1/32) (hprogression : ∃ δ : ℝ, 0<δ ∧ ∃ C : ℝ, 0< C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀≤ d → ∀ M a : F[X], M.Monic → Squarefree M → IsCoprime a M →
      a.degree<(M.natDegree+d : ℕ) → (1-ω)*(M.natDegree : ℝ)≤ d →
      ‖primeProgressionVonMangoldtSum M a d-
        (Nat.card F : ℝ)^(M.natDegree+d)/(polynomialTotient M : ℝ)‖ ≤
          C*(Nat.card F : ℝ)^((1-δ)*(d : ℝ))) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinSmallDivisorError (1/(2-ω)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  obtain ⟨δ,hδ,C,hC,n₀,hb⟩ := hprogression
  let κ : ℝ := 1/(2-ω)
  have hω1 : ω<1 := lt_trans hω32 (by norm_num)
  have hden : 0<2-ω := by linarith
  have hκ : 0<κ := one_div_pos.mpr hden
  have hκ1 : κ<1 := (div_lt_one hden).mpr (by linarith)
  have hratio : (2-ω)*κ≤1 := by dsimp [κ]; rw [mul_one_div_cancel hden.ne']
  let ε := min (δ*(1-κ)/2) (1/4)
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  have hεhalf : ε<1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hq1 : (1 : ℝ)< Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  refine ⟨ε,hε,fun h hh => ?_⟩
  have hc := (twinCoprimeError_isBigO_of_primeProgression hω1 hκ.le hκ1 hratio hδ hC n₀ hb h).trans
    (isBigO_rpow_saving_mono hq1 (b := ε) (min_le_left _ _))
  have hn := isBigO_twinNoncoprimeError_floor hκ.le hκ1.le hεhalf h hh
  refine (hc.add hn).congr_left (fun d => ?_)
  exact (sum_degreeError_eq_coprime_add_noncoprime d _ h).symm

/-- Original progression-input API. -/
theorem exists_twinSmallDivisor_saving_of_progression_inputs
    (hshort : QuadraticShortCharacterBound F) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinSmallDivisorError (1/(2-ω)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  exact exists_twinSmallDivisor_saving_of_progression_bound hω32
    (exists_primeProgression_power_saving hshort hrec hp hω hω32 hq)

/-- Primitive progression-input API, retaining the corrected reciprocal premise. -/
theorem exists_twinSmallDivisor_saving_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound F A₀) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) {ω : ℝ} (hω : 0<ω) (hω32 : ω<1/32)
    (hq : (p : ℝ)^2*(Real.exp 1)^2*(1+50/(1-32*ω))^2< Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinSmallDivisorError (1/(2-ω)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  exact exists_twinSmallDivisor_saving_of_progression_bound hω32
    (exists_primeProgression_power_saving_of_primitive hA₀ hshort hrec hp hω hω32 hq)

/-- The frozen benchmark constant supplies the small-divisor saving at the same
fixed cutoff as the large-divisor estimate. -/
theorem exists_twinSmallDivisor_saving_of_benchmark_card
    (hshort : QuadraticShortCharacterBound F) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) (hq : (685090 : ℝ)*(p : ℝ)^2< Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinSmallDivisorError (1/(2-twinOmega)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  apply exists_twinSmallDivisor_saving_of_progression_inputs hshort hrec hp twinOmega_pos
    twinOmega_lt_one_div_thirtyTwo
  have hp0 : (0 : ℝ)< p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he := mul_lt_mul_of_pos_right twinOmega_second_threshold (sq_pos_of_pos hp0)
  calc
    _ = ((Real.exp 1)^2*(1+50/(1-32*twinOmega))^2)*(p : ℝ)^2 := by ring
    _ < _ := he.trans hq

/-- Primitive small-divisor saving at the unchanged benchmark threshold. -/
theorem exists_twinSmallDivisor_saving_of_benchmark_card_of_primitive
    {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound F A₀) (hrec : CorrectedReciprocalMobiusBound F)
    (hp : Odd p) (hq : (685090 : ℝ)*(p : ℝ)^2< Nat.card F) :
    ∃ ε : ℝ, 0<ε ∧ ∀ h : F[X], h≠0 →
      twinSmallDivisorError (1/(2-twinOmega)) h =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-ε)*(d : ℝ))) := by
  apply exists_twinSmallDivisor_saving_of_primitive hA₀ hshort hrec hp twinOmega_pos
    twinOmega_lt_one_div_thirtyTwo
  have hp0 : (0 : ℝ)< p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he := mul_lt_mul_of_pos_right twinOmega_second_threshold (sq_pos_of_pos hp0)
  calc
    _ = ((Real.exp 1)^2*(1+50/(1-32*twinOmega))^2)*(p : ℝ)^2 := by ring
    _ < _ := he.trans hq

end ChowlaAndTwinPrimeOverFqT
