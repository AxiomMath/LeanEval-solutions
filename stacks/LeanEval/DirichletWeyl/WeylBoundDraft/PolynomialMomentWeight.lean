module

import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PolynomialMomentWeight
open MeasureTheory Set Real
open scoped Topology

/-- Actual unit-interval gluing for nonnegative continuous functions. -/
theorem integral_le_of_unit_bounds {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (b : ℤ → ℝ) (hb : Summable b)
    (hlocal : ∀ n : ℤ, (∫ t in (n : ℝ)..(n : ℝ)+1, g t) ≤ b n) :
    Integrable g ∧ (∫ t : ℝ, g t) ≤ ∑' n : ℤ, b n := by
  have hi (n : ℤ) : IntervalIntegrable g volume (n : ℝ) ((n : ℝ)+1) :=
    hg.intervalIntegrable _ _
  have hs : Summable (fun n : ℤ => ∫ t in (n : ℝ)..(n : ℝ)+1, g t) :=
    hb.of_nonneg_of_le
      (fun n => intervalIntegral.integral_nonneg_of_forall (by linarith) hg0) hlocal
  have he (n : ℤ) : (∫ t in (n : ℝ)..(n : ℝ)+1, g t) =
      ∫ t in Ioc (n : ℝ) ((n : ℝ)+1), g t := intervalIntegral.integral_of_le (by linarith)
  have hn : Summable (fun n : ℤ => ∫ t in Ioc (n : ℝ) ((n : ℝ)+1), ‖g t‖) := by
    simp_rw [Real.norm_of_nonneg (hg0 _)]
    simpa only [he] using hs
  have hgi : Integrable g := by
    have h := integrableOn_iUnion_of_summable_integral_norm (fun n : ℤ => (hi n).1) hn
    simpa only [iUnion_Ioc_intCast,integrableOn_univ] using h
  refine ⟨hgi,?_⟩
  have h := integral_iUnion (fun n : ℤ => measurableSet_Ioc)
    (Set.pairwise_disjoint_Ioc_intCast ℝ)
    (show IntegrableOn g (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ)+1)) by
      simpa only [iUnion_Ioc_intCast,integrableOn_univ] using hgi)
  have heq : (∫ t : ℝ, g t) = ∑' n : ℤ, ∫ t in (n : ℝ)..(n : ℝ)+1, g t := by
    simpa only [iUnion_Ioc_intCast,setIntegral_univ,he] using h
  exact heq.trans_le (hs.tsum_le_tsum hlocal hb)

/-- A fixed, truly summable majorant for the integer partition of the line. -/
theorem summable_weight : Summable (fun n : ℤ => 1/(1+|(n : ℝ)|)^2) := by
  have hn : Summable (fun n : ℕ => 1/(1+(n : ℝ))^2) := by
    simpa [abs_of_nonneg (by positivity : ∀ n : ℕ, 0 ≤ (n : ℝ)+1),Real.rpow_two,add_comm] using
      (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hn

/-- On a unit interval, the inverse-fourth-power weight costs at most sixteen. -/
theorem weight_le (n t : ℝ) (ht : t ∈ Icc n (n+1)) :
    1/(1+|t|)^4 ≤ 16/(1+|n|)^4 := by
  have hnt : |n| ≤ |t|+1 := by
    have h := abs_add_le t (n-t)
    have hdiff : |n-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have he : t+(n-t)=n := by ring
    rw [he] at h
    linarith
  have hpow : (1+|n|)^4 ≤ (2*(1+|t|))^4 := by gcongr; linarith [abs_nonneg t]
  rw [mul_pow] at hpow
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  norm_num at hpow ⊢
  exact hpow

/-- Symmetric interval moments of degree at most two imply summable weighted unit moments. -/
theorem weighted_unit_bound {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    {A V d : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hb : ∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, f t) ≤ A*(T+V)^d) (n : ℤ) :
    (∫ t in (n : ℝ)..(n : ℝ)+1, f t/(1+|t|)^4) ≤
      (16*(A*(1+V)^d))*(1/(1+|(n : ℝ)|)^2) := by
  let R : ℝ := 1+|(n : ℝ)|
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg (n : ℝ)]
  have hR0 : 0 < R := by linarith
  have hg : Continuous (fun t : ℝ => f t/(1+|t|)^4) :=
    hf.div (by fun_prop) (fun t => by positivity)
  have hu : (∫ t in (n : ℝ)..(n : ℝ)+1, f t) ≤ A*(1+V)^d*R^2 := by
    calc
      _ ≤ ∫ t in -R..R, f t := by
        apply intervalIntegral.integral_mono_interval
        · dsimp [R]; linarith [neg_abs_le (n : ℝ)]
        · linarith
        · dsimp [R]; linarith [le_abs_self (n : ℝ)]
        · exact Filter.Eventually.of_forall hf0
        · exact hf.intervalIntegrable _ _
      _ ≤ A*(R+V)^d := hb R hR
      _ ≤ A*((1+V)*R)^d := by
        gcongr
        nlinarith
      _ = A*((1+V)^d*R^d) := by rw [Real.mul_rpow (by positivity) hR0.le]
      _ ≤ A*((1+V)^d*R^2) := by
        gcongr
        simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hR hd2
      _ = _ := by ring
  calc
    _ ≤ ∫ t in (n : ℝ)..(n : ℝ)+1, (16/R^4)*f t := by
      apply intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _)
        ((hf.const_mul _).intervalIntegrable _ _)
      intro t ht
      have hw := mul_le_mul_of_nonneg_right (weight_le n t ht) (hf0 t)
      simpa only [one_div,div_eq_mul_inv,R,one_mul,mul_comm (f t)] using hw
    _ = (16/R^4)*(∫ t in (n : ℝ)..(n : ℝ)+1, f t) := intervalIntegral.integral_const_mul _ _
    _ ≤ (16/R^4)*(A*(1+V)^d*R^2) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by dsimp [R] at *; field_simp

/-- Polynomial moment bounds yield an actual whole-line weighted integral, with a universal
constant and the original offset exponent. -/
theorem exists_weighted_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℝ → ℝ), Continuous f → (∀ t, 0 ≤ f t) →
    ∀ A V d : ℝ, 0 ≤ A → 0 ≤ V → 0 ≤ d → d ≤ 2 →
    (∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, f t) ≤ A*(T+V)^d) →
    Integrable (fun t : ℝ => f t/(1+|t|)^4) ∧
    (∫ t : ℝ, f t/(1+|t|)^4) ≤ K*A*(1+V)^d := by
  let B : ℝ := ∑' n : ℤ, 1/(1+|(n : ℝ)|)^2
  have hB : 0 ≤ B := tsum_nonneg (fun n => by positivity)
  refine ⟨16*(1+B),by positivity,?_⟩
  intro f hf hf0 A V d hA hV hd hd2 hb
  obtain ⟨hi,hbound⟩ := integral_le_of_unit_bounds (hf.div (by fun_prop) (fun t => by positivity))
    (fun t => div_nonneg (hf0 t) (by positivity))
    (fun n : ℤ => (16*(A*(1+V)^d))*(1/(1+|(n : ℝ)|)^2))
    (summable_weight.mul_left _) (weighted_unit_bound hf hf0 hA hV hd hd2 hb)
  refine ⟨hi,hbound.trans ?_⟩
  rw [tsum_mul_left]
  change (16*(A*(1+V)^d))*B ≤ _
  have h : 0 ≤ A*(1+V)^d := by positivity
  nlinarith

end DirichletWeylBound.PolynomialMomentWeight
