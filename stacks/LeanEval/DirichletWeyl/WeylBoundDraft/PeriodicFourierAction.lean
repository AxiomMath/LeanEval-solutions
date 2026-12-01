module
import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierDilation
import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeDigitSums
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierTransfer

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicFourierTransfer
open MeasureTheory CuspFourierPhase

lemma sum_zmod (p : ℕ) [NeZero p] (f : ℕ → ℂ) :
    (∑ b : ZMod p, f b.val)=∑ b ∈ Finset.range p, f b := by
  rw [← Fin.sum_univ_eq_sum_range]
  have h := (ZMod.finEquiv p).toEquiv.sum_comp (fun b : ZMod p => f b.val)
  change (∑ b : Fin p, f (ZMod.finEquiv p b).val)=_ at h
  simpa only [HeckeDigitSums.val_finEquiv] using h.symm

lemma coeff_transfer_zmod (p : ℕ) [NeZero p] {f : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (n : ℤ) :
    coeff (fun x => ∑ b : ZMod p, f ((x+b.val)/p)) n = (p:ℂ)*coeff f ((p:ℤ)*n) := by
  have he : (fun x : ℝ => ∑ b : ZMod p, f ((x+b.val)/p)) =
      (fun x : ℝ => ∑ b ∈ Finset.range p, f ((x+b)/p)) :=
    funext (fun x => sum_zmod p (fun b => f ((x+b)/p)))
  rw [he]
  exact coeff_transfer p (Nat.pos_of_ne_zero (NeZero.ne p)) hfper hf n

lemma integrable_branch (p : ℕ) (hp : 0 < p) {f : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) (b : ℝ) :
    IntegrableOn (fun x => f ((x+b)/p)) (Set.Ico (0:ℝ) 1) := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hh := (integrable_all hfper hf (b/p) ((1+b)/p)).comp_mul_right (c := (p:ℝ)⁻¹)
  simp only [div_inv_eq_mul] at hh
  have he₀ : b/(p:ℝ)*p=b := by field_simp
  have he₁ : ((1:ℝ)+b)/p*p=1+b := by field_simp
  rw [he₀,he₁] at hh
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
  simpa only [sub_self,add_sub_cancel_right,div_eq_mul_inv] using hh.comp_add_right b

lemma integrable_dilation (p : ℕ) (hp : 0 < p) {f : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1)) :
    IntegrableOn (fun x => f ((p:ℝ)*x)) (Set.Ico (0:ℝ) 1) := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
  simpa only [zero_div,div_self hp0] using (integrable_all hfper hf 0 (p:ℝ)).comp_mul_left (c := (p:ℝ))

lemma coeff_add {f g : ℝ → ℂ} (hf : IntegrableOn f (Set.Ico (0:ℝ) 1))
    (hg : IntegrableOn g (Set.Ico (0:ℝ) 1)) (n : ℤ) :
    coeff (fun x => f x+g x) n=coeff f n+coeff g n := by
  unfold coeff
  simp_rw [mul_add]
  exact integral_add (weighted_integrable hf n) (weighted_integrable hg n)

lemma coeff_const_mul (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    coeff (fun x => c*f x) n=c*coeff f n := by
  unfold coeff
  simp_rw [mul_left_comm (phase (-n) _) c]
  exact integral_const_mul c _

/-- Scalar action with independently integrable source heights and exact character weight. -/
theorem coeff_action (p : ℕ) [NeZero p] {f g : ℝ → ℂ}
    (hfper : Function.Periodic f 1) (hf : IntegrableOn f (Set.Ico (0:ℝ) 1))
    (hgper : Function.Periodic g 1) (hg : IntegrableOn g (Set.Ico (0:ℝ) 1))
    (a c : ℂ) (n : ℤ) :
    coeff (fun x => a*((∑ b : ZMod p, f ((x+b.val)/p))+c*g ((p:ℝ)*x))) n =
      a*((p:ℂ)*coeff f ((p:ℤ)*n)+c*(if (p:ℤ) ∣ n then coeff g (n/(p:ℤ)) else 0)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hi : IntegrableOn (fun x => ∑ b : ZMod p, f ((x+b.val)/p)) (Set.Ico (0:ℝ) 1) :=
    integrable_finsetSum Finset.univ (fun b _ => integrable_branch p hp hfper hf b.val)
  rw [coeff_const_mul,coeff_add hi ((integrable_dilation p hp hgper hg).const_mul c),
    coeff_transfer_zmod p hfper hf,coeff_const_mul,coeff_dilation p hp hgper hg]

end DirichletWeylBound.PeriodicFourierTransfer
