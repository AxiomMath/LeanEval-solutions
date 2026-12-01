module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanPartition
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorizontalMeanFold
open MeasureTheory HorizontalMeanPartition

/-- Exact two-interval folding uses only the stated integrability and actual periodicity. -/
theorem fold (a F : ℝ → ℂ) (c : ℂ) (hF : Function.Periodic F 1)
    (ha : ∀ x ∈ Set.Ioo (0:ℝ) 1, a x + a (x+1) = c)
    (h0 : IntervalIntegrable (fun x => a x * F x) volume 0 1)
    (h1 : IntervalIntegrable (fun x => a x * F x) volume 1 2) :
    (∫ x in (0:ℝ)..2, a x * F x) = c * ∫ x in (0:ℝ)..1, F x := by
  have hs : IntervalIntegrable (fun x => a (x+1) * F (x+1)) volume 0 1 := by
    convert h1.comp_add_right 1 using 1 <;> norm_num
  have hi : (∫ x in (0:ℝ)..1, a (x+1) * F (x+1)) = ∫ x in (1:ℝ)..2, a x * F x := by
    convert intervalIntegral.integral_comp_add_right (fun x => a x * F x)
      (a := (0:ℝ)) (b := 1) 1 using 1
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1, ← hi,
    ← intervalIntegral.integral_add h0 hs]
  calc
    _ = ∫ x in (0:ℝ)..1, c * F x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx
      intro hxi
      have hx' : x ∈ Set.Ioo (0:ℝ) 1 := by
        have : x ∈ Set.Ioc (0:ℝ) 1 := by simpa using hxi
        exact ⟨this.1, lt_of_le_of_ne this.2 hx⟩
      rw [hF x, ← add_mul, ha x hx']
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Full real-line folding, with actual support and absolute integrability supplied. -/
theorem full_fold (a F : ℝ → ℂ) (c : ℂ) (hF : Function.Periodic F 1)
    (ha : ∀ x ∈ Set.Ioo (0:ℝ) 1, a x + a (x+1) = c)
    (hs : Function.support a ⊆ Set.Icc (0:ℝ) 2)
    (hi : Integrable (fun x => a x * F x)) :
    (∫ x : ℝ, a x * F x) = c * ∫ x in (0:ℝ)..1, F x := by
  calc
    _ = ∫ x in Set.Icc (0:ℝ) 2, a x * F x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have : a x = 0 := by by_contra hn; exact hx (hs hn)
      simp only [this, zero_mul]
    _ = ∫ x in (0:ℝ)..2, a x * F x := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
    _ = _ := fold a F c hF ha hi.intervalIntegrable hi.intervalIntegrable

/-- The concrete original cutoff extracts the true horizontal mean. -/
theorem cutoff_fold (F : ℝ → ℂ) (hF : Function.Periodic F 1)
    (h0 : IntervalIntegrable (fun x => (cutoff x : ℂ) * F x) volume 0 1)
    (h1 : IntervalIntegrable (fun x => (cutoff x : ℂ) * F x) volume 1 2) :
    (∫ x in (0:ℝ)..2, (cutoff x : ℂ) * F x) = ∫ x in (0:ℝ)..1, F x := by
  simpa using fold (fun x => (cutoff x : ℂ)) F 1 hF
    (fun x hx => by exact_mod_cast cutoff_add_one ⟨hx.1.le,hx.2.le⟩) h0 h1

/-- Its horizontal second derivative contributes exactly zero. -/
theorem second_fold (F : ℝ → ℂ) (hF : Function.Periodic F 1)
    (h0 : IntervalIntegrable (fun x => ((deriv (deriv cutoff) x : ℝ) : ℂ) * F x) volume 0 1)
    (h1 : IntervalIntegrable (fun x => ((deriv (deriv cutoff) x : ℝ) : ℂ) * F x) volume 1 2) :
    (∫ x in (0:ℝ)..2, ((deriv (deriv cutoff) x : ℝ) : ℂ) * F x) = 0 := by
  simpa using fold (fun x => ((deriv (deriv cutoff) x : ℝ) : ℂ)) F 0 hF
    (fun x hx => by exact_mod_cast second_add_one hx) h0 h1

/-- The smooth compact partition extracts the actual mean from a full real-line integral. -/
theorem full_cutoff_fold (F : ℝ → ℂ) (hF : Function.Periodic F 1)
    (hi : Integrable (fun x => (cutoff x : ℂ) * F x)) :
    (∫ x : ℝ, (cutoff x : ℂ) * F x) = ∫ x in (0:ℝ)..1, F x := by
  apply (full_fold (fun x => (cutoff x : ℂ)) F 1 hF
    (fun x hx => by exact_mod_cast cutoff_add_one ⟨hx.1.le,hx.2.le⟩) _ hi).trans (one_mul _)
  intro x hx
  apply support_cutoff
  apply subset_tsupport cutoff
  intro hz
  exact hx (by simp [hz])

/-- Full real-line horizontal second derivatives vanish against an integrable periodic pairing. -/
theorem full_second_fold (F : ℝ → ℂ) (hF : Function.Periodic F 1)
    (hi : Integrable (fun x => ((deriv (deriv cutoff) x : ℝ) : ℂ) * F x)) :
    (∫ x : ℝ, ((deriv (deriv cutoff) x : ℝ) : ℂ) * F x) = 0 := by
  apply (full_fold (fun x => ((deriv (deriv cutoff) x : ℝ) : ℂ)) F 0 hF
    (fun x hx => by exact_mod_cast second_add_one hx) _ hi).trans (zero_mul _)
  intro x hx
  apply support_cutoff
  apply tsupport_deriv_subset
  apply support_deriv_subset
  intro hz
  exact hx (by simp [hz])

end DirichletWeylBound.HorizontalMeanFold
