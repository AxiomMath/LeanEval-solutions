module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicFourierTransfer
open MeasureTheory CuspFourierPhase

/-- Literal negative-phase Fourier coefficient over one horizontal period. -/
@[expose] def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in Set.Ico (0:ℝ) 1, phase (-n) x * f x

lemma coeff_interval (f : ℝ → ℂ) (n : ℤ) :
    coeff f n = ∫ x in (0:ℝ)..1, phase (-n) x * f x := by
  rw [coeff,integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

lemma phase_add (n : ℤ) (x y : ℝ) : phase n (x+y)=phase n x*phase n y := by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma phase_mul_nat (n : ℤ) (p : ℕ) (x : ℝ) :
    phase n ((p:ℝ)*x)=phase ((p:ℤ)*n) x := by
  unfold phase frequency
  congr 1
  push_cast
  ring

lemma phase_add_int (n k : ℤ) (x : ℝ) : phase n (x+k)=phase n x := by
  simpa only [zsmul_eq_mul,mul_one] using ((periodic n).int_mul k x)

lemma weighted_periodic {f : ℝ → ℂ} (hp : Function.Periodic f 1) (n : ℤ) :
    Function.Periodic (fun x => phase (-n) x*f x) 1 := by
  intro x
  change phase (-n) (x+1)*f (x+1)=phase (-n) x*f x
  rw [periodic,hp]

lemma weighted_integrable {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (n : ℤ) :
    IntegrableOn (fun x => phase (-n) x*f x) (Set.Ico (0:ℝ) 1) := by
  apply Integrable.bdd_mul hf (smooth (-n)).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => le_of_eq (norm_phase (-n) x))

lemma integrable_all {f : ℝ → ℂ} (hp : Function.Periodic f 1)
    (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hp.intervalIntegrable₀ (by norm_num) ((intervalIntegrable_iff_integrableOn_Ico_of_le
    (by norm_num : (0:ℝ) ≤ 1)).mpr hf) a b

/-- The integral of all inverse branches of multiplication by p. -/
lemma integral_transfer (p : ℕ) (hp : 0 < p) {g : ℝ → ℂ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) :
    (∫ x in (0:ℝ)..1, ∑ b ∈ Finset.range p, g ((x+b)/p)) =
      (p:ℂ)*(∫ x in (0:ℝ)..1, g x) := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hb (b : ℕ) : IntervalIntegrable (fun x : ℝ => g ((x+b)/p)) volume 0 1 := by
    have hh := (hg ((b:ℝ)/p) ((1+b)/p)).comp_mul_right (c := (p:ℝ)⁻¹)
    simp only [div_inv_eq_mul] at hh
    have he₀ : (b:ℝ)/p*p=b := div_mul_cancel₀ _ hp0
    have he₁ : ((1:ℝ)+b)/p*p=1+b := div_mul_cancel₀ _ hp0
    rw [he₀,he₁] at hh
    simpa only [sub_self,add_sub_cancel_right,div_eq_mul_inv] using hh.comp_add_right (b:ℝ)
  rw [intervalIntegral.integral_finsetSum (fun b _ => hb b)]
  simp_rw [add_div,intervalIntegral.integral_comp_div_add _ hp0,
    Complex.real_smul,Complex.ofReal_natCast,zero_div,zero_add]
  rw [← Finset.mul_sum]
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)/p) (n := p) (fun k hk => hg _ _)
  congr 1
  have hend (b : ℕ) : (1:ℝ)/p+(b:ℝ)/p=((b+1:ℕ):ℝ)/p := by
    rw [← add_div,Nat.cast_add,Nat.cast_one,add_comm]
  simp_rw [hend]
  simpa only [Nat.cast_zero,zero_div,div_self hp0] using hs

lemma phase_branch (p : ℕ) (hp : 0 < p) (n : ℤ) (b : ℕ) (x : ℝ) :
    phase (-((p:ℤ)*n)) ((x+b)/p)=phase (-n) x := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  rw [neg_mul_eq_mul_neg,← phase_mul_nat]
  rw [mul_div_cancel₀ _ hp0]
  simpa only [Int.cast_natCast] using phase_add_int (-n) (b:ℤ) x

/-- The true Fourier coefficient of the finite inverse-branch sum has the factor p. -/
theorem coeff_transfer (p : ℕ) (hp : 0 < p) {f : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (n : ℤ) :
    coeff (fun x => ∑ b ∈ Finset.range p, f ((x+b)/p)) n = (p:ℂ)*coeff f ((p:ℤ)*n) := by
  rw [coeff_interval,coeff_interval]
  simp_rw [Finset.mul_sum]
  have he (x : ℝ) (b : ℕ) : phase (-n) x*f ((x+b)/p) =
      phase (-((p:ℤ)*n)) ((x+b)/p)*f ((x+b)/p) := by rw [phase_branch p hp]
  simp_rw [he]
  exact integral_transfer p hp (integrable_all (weighted_periodic hfper _)
    (weighted_integrable hf _))

end DirichletWeylBound.PeriodicFourierTransfer
