import Mathlib
import LeanEval.Chowla.ChowlaDraft.DivisorBound
import LeanEval.Chowla.ChowlaDraft.ExponentialSaving
import LeanEval.Chowla.ChowlaDraft.MobiusBounds
import LeanEval.Chowla.ChowlaDraft.WeightedTwinDivisorSplit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Noncoprime moduli in the twin-prime problem

Splitting the small-modulus progression error into coprime and noncoprime parts, and bounding the noncoprime part by proper-power exceptional sets, giving a square-root-scale bound with a saving below one half.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid Filter Asymptotics
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- The noncoprime part of the small-modulus progression error. -/
noncomputable def twinNoncoprimeError (d : ℕ) (h : F[X]) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), (k : ℝ)*∑' M : MonicDegree F k,
    (moebius M.val : ℝ)*(if IsCoprime M.val h then 0 else twinDivisorProgression d h M.val)

/-- The coprime part of the small-modulus progression error. -/
noncomputable def twinCoprimeError (d : ℕ) (h : F[X]) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), (k : ℝ)*∑' M : MonicDegree F k,
    (moebius M.val : ℝ)*(if IsCoprime M.val h then twinDivisorProgressionError d h M.val else 0)

/-- Exact separation of the two kinds of progression discrepancy. -/
theorem sum_degreeError_eq_coprime_add_noncoprime (d K : ℕ) (h : F[X]) :
    (∑ k ∈ Finset.range (K+1), twinDivisorDegreeError d h k) =
      twinCoprimeError d h K+twinNoncoprimeError d h K := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun _ => Fintype.ofFinite _
  unfold twinCoprimeError twinNoncoprimeError twinDivisorDegreeError
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_add]
  congr 1
  simp only [tsum_fintype, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro M _
  unfold twinDivisorProgressionError
  split_ifs <;> ring

omit [Finite F] in
/-- Above the shift degree, a noncoprime divisor can contribute only at a proper power. -/
theorem proper_power_of_noncoprime_vonMangoldt {d : ℕ} {h : F[X]} (hh : h≠0)
    (hd : h.natDegree< d) (f : MonicDegree F d) {M : F[X]} (hMf : M∣f.val)
    (hcop : ¬IsCoprime M h) (hΛ : vonMangoldt (f.val+h)≠0) :
    f.val+h ∈ properMonicPowers F d := by
  have hhdeg : h.degree< d := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  have hg := (Submission.ChowlaAndTwinPrimeOverFqT.monicDegreeTranslateEquiv d h hhdeg f).prop
  change (f.val+h).Monic ∧ (f.val+h).natDegree=d at hg
  apply Submission.ChowlaAndTwinPrimeOverFqT.mem_properMonicPowers_of_weight hg.1 hg.2 hΛ
  intro hirr
  have hndvd : ¬(f.val+h)∣h := by
    intro hdiv
    have hle := natDegree_le_of_dvd hdiv hh
    rw [hg.2] at hle
    omega
  have hc : IsCoprime (f.val+h) h := hirr.coprime_iff_not_dvd.mpr hndvd
  have hc' : IsCoprime f.val h := by
    apply IsCoprime.of_add_mul_left_left (z := (1 : F[X]))
    simpa only [mul_one] using hc
  exact hcop (hc'.of_isCoprime_of_dvd_left hMf)

omit [Finite F] in
/-- A single noncoprime weighted term is bounded by the proper-power indicator. -/
theorem norm_noncoprime_vonMangoldt_le_indicator {d : ℕ} {h : F[X]} (hh : h≠0)
    (hd : h.natDegree< d) (f : MonicDegree F d) {M : F[X]} (hMf : M∣f.val) :
    ‖(moebius M : ℝ)*(if IsCoprime M h then 0 else (vonMangoldt (f.val+h) : ℝ))‖ ≤
      if f.val+h ∈ properMonicPowers F d then (d : ℝ) else 0 := by
  have hμ : ‖(moebius M : ℝ)‖≤1 := by
    simpa only [Int.norm_cast_real] using Submission.ChowlaAndTwinPrimeOverFqT.norm_moebius_le_one M
  by_cases hc : IsCoprime M h
  · simp only [hc,ite_true,mul_zero,norm_zero]
    split_ifs <;> positivity
  by_cases hΛ : vonMangoldt (f.val+h)=0
  · simp only [hc,ite_false,hΛ,Nat.cast_zero,mul_zero,norm_zero]
    split_ifs <;> positivity
  have hp := proper_power_of_noncoprime_vonMangoldt hh hd f hMf hc hΛ
  have hhdeg : h.degree< d := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  have hg := (Submission.ChowlaAndTwinPrimeOverFqT.monicDegreeTranslateEquiv d h hhdeg f).prop
  change (f.val+h).Monic ∧ (f.val+h).natDegree=d at hg
  rw [ite_eq_right hc,ite_eq_left hp,norm_mul,Real.norm_natCast]
  calc
    _ ≤ (vonMangoldt (f.val+h) : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (vonMangoldt (f.val+h)))
    _ ≤ d := by exact_mod_cast (vonMangoldt_le_natDegree _).trans_eq hg.2

/-- A degree block is controlled by the nonnegative proper-power indicator block. -/
theorem norm_twinNoncoprimeDegree_le {d k : ℕ} {h : F[X]} (hh : h≠0)
    (hd : h.natDegree< d) (hk : k≤ d) :
    ‖(k : ℝ)*∑' M : MonicDegree F k,
      (moebius M.val : ℝ)*(if IsCoprime M.val h then 0 else twinDivisorProgression d h M.val)‖ ≤
    (k : ℝ)*∑' M : MonicDegree F k, ∑' N : MonicDegree F (d-k),
      if N.val*M.val+h ∈ properMonicPowers F d then (d : ℝ) else 0 := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun _ => Fintype.ofFinite _
  have he (M : MonicDegree F k) :
      (moebius M.val : ℝ)*(if IsCoprime M.val h then 0 else twinDivisorProgression d h M.val) =
      ∑ N : MonicDegree F (d-k), (moebius M.val : ℝ)*
        (if IsCoprime M.val h then 0 else (vonMangoldt (N.val*M.val+h) : ℝ)) := by
    unfold twinDivisorProgression
    rw [M.prop.2]
    by_cases hc : IsCoprime M.val h
    · simp only [hc,ite_true,mul_zero,Finset.sum_const_zero]
    · simp only [hc,ite_false,tsum_fintype,Finset.mul_sum,add_comm]
  rw [norm_mul,Real.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  simp only [tsum_fintype,he]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro M _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro N _
  let f : MonicDegree F d := ⟨N.val*M.val,N.prop.1.mul M.prop.1,by
    rw [natDegree_mul N.prop.1.ne_zero M.prop.1.ne_zero,N.prop.2,M.prop.2]
    exact Nat.sub_add_cancel hk⟩
  exact norm_noncoprime_vonMangoldt_le_indicator hh hd f (dvd_mul_left M.val N.val)

/-- Extending the cutoff after taking absolute values and reindexing by divisors
leaves a single proper-power exceptional set. -/
theorem norm_twinNoncoprimeError_le_divisor_sum {d K : ℕ} {h : F[X]}
    (hh : h≠0) (hd : h.natDegree< d) (hK : K≤ d) :
    ‖twinNoncoprimeError d h K‖ ≤
      ∑' f : MonicDegree F d, ∑' M : monicDivisors f.val,
        (M.val.natDegree : ℝ)*(if f.val+h ∈ properMonicPowers F d then (d : ℝ) else 0) := by
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun _ => Fintype.ofFinite _
  let T : ℕ → ℝ := fun k => (k : ℝ)*∑' M : MonicDegree F k,
    ∑' N : MonicDegree F (d-k),
      if N.val*M.val+h ∈ properMonicPowers F d then (d : ℝ) else 0
  have hT (k : ℕ) : 0≤ T k := by
    dsimp [T]
    apply mul_nonneg (Nat.cast_nonneg k)
    apply tsum_nonneg
    intro M
    apply tsum_nonneg
    intro N
    split_ifs <;> positivity
  calc
    _ ≤ ∑ k ∈ Finset.range (K+1), T k := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      exact norm_twinNoncoprimeDegree_le hh hd
        (le_trans (by have := Finset.mem_range.mp hk; omega) hK)
    _ ≤ ∑ k ∈ Finset.range (d+1), T k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hK 1)) (fun k _ _ => hT k)
    _ = _ := by
      rw [tsum_monicDegree_divisors_weighted d
        (fun f M : F[X] => (M.natDegree : ℝ)*
          (if f+h ∈ properMonicPowers F d then (d : ℝ) else 0))]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [T]
      simp only [tsum_fintype,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      simp only [M.prop.2]

/-- A bound on the number of monic divisors gives a cubic proper-power majorant. -/
theorem norm_twinNoncoprimeError_le_card_bound {d K : ℕ} {h : F[X]}
    (hh : h≠0) (hd : h.natDegree< d) (hK : K≤ d) {B : ℝ} (hB : 0≤ B)
    (hcard : ∀ f : MonicDegree F d, (Nat.card (monicDivisors f.val) : ℝ)≤ B) :
    ‖twinNoncoprimeError d h K‖ ≤ B*(d : ℝ)^3*(Nat.card F : ℝ)^(d/2) := by
  let : Fintype (MonicDegree F d) := Fintype.ofFinite _
  let : ∀ f : MonicDegree F d, Fintype (monicDivisors f.val) := fun f =>
    (finite_monicDivisors f.prop.1.ne_zero).fintype
  have hinner (f : MonicDegree F d) :
      (∑' M : monicDivisors f.val,
        (M.val.natDegree : ℝ)*(if f.val+h ∈ properMonicPowers F d then (d : ℝ) else 0)) ≤
      if f.val+h ∈ properMonicPowers F d then B*(d : ℝ)^2 else 0 := by
    by_cases hp : f.val+h ∈ properMonicPowers F d
    · simp only [hp,ite_true,tsum_fintype]
      calc
        _ ≤ ∑ _M : monicDivisors f.val, (d : ℝ)*(d : ℝ) := by
          apply Finset.sum_le_sum
          intro M _
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg d)
          exact_mod_cast (natDegree_le_of_dvd M.prop.2 f.prop.1.ne_zero).trans_eq f.prop.2
        _ = (Nat.card (monicDivisors f.val) : ℝ)*(d : ℝ)^2 := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,pow_two]
        _ ≤ B*(d : ℝ)^2 := mul_le_mul_of_nonneg_right (hcard f) (sq_nonneg _)
    · simp only [hp,ite_false,mul_zero,tsum_zero,le_refl]
  have hhdeg : h.degree< d := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  have hcount : (∑' f : MonicDegree F d,
      if f.val+h ∈ properMonicPowers F d then (1 : ℝ) else 0) =
      ((properMonicPowers F d).ncard : ℝ) := by
    rw [Submission.ChowlaAndTwinPrimeOverFqT.tsum_monicDegree_translate d h hhdeg
      (fun f => if f ∈ properMonicPowers F d then (1 : ℝ) else 0)]
    have he : properMonicPowers F d ∩ {f : F[X] | f.Monic ∧ f.natDegree=d} =
        properMonicPowers F d := by
      apply Set.inter_eq_left.mpr
      rintro f ⟨g,m,hg,_,_,hpow,hd⟩
      exact ⟨hpow.symm ▸ hg.pow m,hd⟩
    have hn := Submission.ChowlaAndTwinPrimeOverFqT.tsum_monicDegree_indicator d
      (properMonicPowers F d) 1
    rw [he,mul_one,tsum_fintype] at hn
    rw [tsum_fintype]
    exact_mod_cast hn
  calc
    _ ≤ ∑' f : MonicDegree F d, ∑' M : monicDivisors f.val,
        (M.val.natDegree : ℝ)*(if f.val+h ∈ properMonicPowers F d then (d : ℝ) else 0) :=
      norm_twinNoncoprimeError_le_divisor_sum hh hd hK
    _ ≤ ∑' f : MonicDegree F d,
        if f.val+h ∈ properMonicPowers F d then B*(d : ℝ)^2 else 0 := by
      simp only [tsum_fintype]
      exact Finset.sum_le_sum (fun f _ => by simpa only [tsum_fintype] using hinner f)
    _ = B*(d : ℝ)^2*((properMonicPowers F d).ncard : ℝ) := by
      rw [← hcount,← tsum_mul_left]
      apply tsum_congr
      intro f
      split_ifs <;> simp only [mul_one,mul_zero]
    _ ≤ B*(d : ℝ)^2*((d : ℝ)*(Nat.card F : ℝ)^(d/2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (sq_nonneg _))
      exact_mod_cast ncard_properMonicPowers_le (F := F) d
    _ = _ := by ring

/-- The noncoprime aggregate has a square-root-scale bound with an arbitrary
positive divisor-count loss. The constant is uniform in the shift and cutoff. -/
theorem exists_const_twinNoncoprimeError_le (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ h : F[X], h≠0 → ∀ d : ℕ, h.natDegree< d →
      ∀ K : ℕ, K≤ d → ‖twinNoncoprimeError d h K‖ ≤
        C*(d : ℝ)^3*(Nat.card F : ℝ)^((1/2+η)*(d : ℝ)) := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ)< Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := zero_lt_one.trans hq
  obtain ⟨C,hC,hdiv⟩ := card_monicDivisors_le_const_rpow (F := F) η hη
  refine ⟨C,hC,fun h hh d hd K hK => ?_⟩
  have hb := norm_twinNoncoprimeError_le_card_bound hh hd hK
    (B := C*(Nat.card F : ℝ)^(η*(d : ℝ))) (by positivity)
    (fun f => by simpa only [f.prop.2] using hdiv f.val f.prop.1.ne_zero)
  have hhalf : ((d/2 : ℕ) : ℝ)≤(d : ℝ)/2 := by
    have hl : ((d/2 : ℕ) : ℝ)*2≤(d : ℝ) := by exact_mod_cast Nat.div_mul_le_self d 2
    linarith
  have hexp : (Nat.card F : ℝ)^(η*(d : ℝ))*(Nat.card F : ℝ)^(d/2) ≤
      (Nat.card F : ℝ)^((1/2+η)*(d : ℝ)) := by
    rw [← Real.rpow_natCast (Nat.card F : ℝ) (d/2),← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    linarith
  calc
    _ ≤ (C*(Nat.card F : ℝ)^(η*(d : ℝ)))*(d : ℝ)^3*(Nat.card F : ℝ)^(d/2) := hb
    _ = (C*(d : ℝ)^3)*((Nat.card F : ℝ)^(η*(d : ℝ))*(Nat.card F : ℝ)^(d/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Every saving below one half is valid for any cutoff bounded by the degree. -/
theorem isBigO_twinNoncoprimeError_of_cutoff {δ : ℝ} (hδ : δ<1/2)
    (K : ℕ → ℕ) (hK : ∀ d, K d≤ d) (h : F[X]) (hh : h≠0) :
    (fun d : ℕ => twinNoncoprimeError d h (K d)) =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δ)*(d : ℝ))) := by
  let η : ℝ := (1/2-δ)/2
  have hη : 0<η := by dsimp [η]; linarith
  obtain ⟨C,hC,hbound⟩ := exists_const_twinNoncoprimeError_le (F := F) η hη
  have hb : (fun d : ℕ => twinNoncoprimeError d h (K d)) =O[atTop]
      (fun d : ℕ => (d : ℝ)^3*(Nat.card F : ℝ)^((1/2+η)*(d : ℝ))) := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (h.natDegree+1)] with d hd
    rw [Real.norm_of_nonneg (by positivity :
      0≤(d : ℝ)^3*(Nat.card F : ℝ)^((1/2+η)*(d : ℝ)))]
    simpa only [mul_assoc] using hbound h hh d (by omega) (K d) (hK d)
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  exact hb.trans (isLittleO_nat_pow_mul_rpow hq (by dsimp [η]; linarith : 1/2+η<1-δ) 3).isBigO

/-- Linear cutoffs, including both boundary slopes, admit every saving below one half. -/
theorem isBigO_twinNoncoprimeError_floor {κ δ : ℝ} (hκ : 0≤κ) (hκ1 : κ≤1)
    (hδ : δ<1/2) (h : F[X]) (hh : h≠0) :
    (fun d : ℕ => twinNoncoprimeError d h ⌊κ*(d : ℝ)⌋₊) =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δ)*(d : ℝ))) := by
  apply isBigO_twinNoncoprimeError_of_cutoff hδ _ _ h hh
  intro d
  have hf := (Nat.floor_le (mul_nonneg hκ (Nat.cast_nonneg d))).trans
    (mul_le_mul_of_nonneg_right hκ1 (Nat.cast_nonneg d))
  simpa only [one_mul,Nat.cast_le] using hf

/-- A fixed saving is chosen before every shift and every cutoff function. -/
theorem exists_uniform_twinNoncoprimeError_saving :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 → ∀ K : ℕ → ℕ, (∀ d, K d≤ d) →
      (fun d : ℕ => twinNoncoprimeError d h (K d)) =O[atTop]
        (fun d : ℕ => (Nat.card F : ℝ)^((1-δ)*(d : ℝ))) := by
  exact ⟨1/4,by norm_num,fun h hh K hK =>
    isBigO_twinNoncoprimeError_of_cutoff (by norm_num) K hK h hh⟩

end ChowlaAndTwinPrimeOverFqT
