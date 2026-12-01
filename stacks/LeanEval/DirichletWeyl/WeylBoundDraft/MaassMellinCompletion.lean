module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinStripBound

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MaassMellinCompletion

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

/-- The actual scalar Maass Mellin integral, with conductor normalization. -/
noncomputable def completed (F : ℝ → ℂ) (Q : ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ)^(s-1/2) * ∫ y : ℝ in Ioi 0, F y*(y : ℂ)^(s-3/2)

lemma mellin_profile_eq (F : ℝ → ℂ) {Q : ℝ} (hQ : 0 < Q) (s : ℂ) :
    mellin (MaassMellinProfile.profile F Q) s = completed F Q s := by
  change mellin (fun x : ℝ => (x : ℂ)^(-1/2 : ℂ) • F (x/Q)) s = _
  rw [mellin_cpow_smul, show s+(-1/2 : ℂ)=s-1/2 by ring]
  have he := mellin_comp_mul_right F (s-1/2) (inv_pos.mpr hQ)
  simp only [← div_eq_mul_inv, smul_eq_mul] at he
  rw [he]
  rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hQ.le, ← Complex.cpow_neg, neg_neg]
  unfold completed mellin
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ => by
    rw [show (s-1/2)-1=s-3/2 by ring, smul_eq_mul, mul_comm]

variable {F : ℝ → ℂ} {Q : ℝ} {ε : ℂ}

lemma profile_convergent (hQ : 0 < Q) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) (s : ℂ) :
    MellinConvergent (MaassMellinProfile.profile F Q) s := by
  simpa only [MaassMellinProfile.pair] using
    ((MaassMellinProfile.strong F hQ ε hε hc hd hi).hasMellin s).1

/-- Inversion and cusp decay prove convergence at both ends for every complex parameter. -/
theorem integrable (hQ : 0 < Q) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) (s : ℂ) :
    IntegrableOn (fun y : ℝ => F y*(y : ℂ)^(s-3/2)) (Ioi 0) := by
  have hp := profile_convergent hQ hε hc hd hi s
  change MellinConvergent (fun x : ℝ => (x : ℂ)^(-1/2 : ℂ) • F (x/Q)) s at hp
  rw [MellinConvergent.cpow_smul] at hp
  have hm := (MellinConvergent.comp_mul_left (f := F) (s := s+(-1/2 : ℂ))
    (inv_pos.mpr hQ)).mp (by simpa only [inv_mul_eq_div] using hp)
  simpa only [MellinConvergent, smul_eq_mul, show s+(-1/2 : ℂ)-1=s-3/2 by ring,
    mul_comm] using hm

/-- Entire completion constructed from the genuine integral. -/
theorem differentiable (hQ : 0 < Q) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) :
    Differentiable ℂ (completed F Q) := by
  have hs := MaassMellinProfile.strong F hQ ε hε hc hd hi
  have h := hs.differentiable_Λ
  rw [hs.Λ_eq] at h
  simp only [MaassMellinProfile.pair] at h
  simpa only [funext (mellin_profile_eq F hQ)] using h

/-- The actual inversion law gives the scalar functional equation. -/
theorem functional_equation (hQ : 0 < Q) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) (s : ℂ) :
    completed F Q (1-s) = ε*completed F Q s := by
  have hs := MaassMellinProfile.strong F hQ ε hε hc hd hi
  have h := (MaassMellinProfile.pair F hQ ε hε hc hd hi).functional_equation s
  rw [hs.Λ_eq, hs.symm_Λ_eq] at h
  simp only [MaassMellinProfile.pair, Complex.ofReal_one, smul_eq_mul] at h
  simpa only [mellin_profile_eq F hQ] using h

/-- Absolute convergence gives boundedness on every real strip, stronger than exponential growth. -/
theorem exists_strip_bound (hQ : 0 < Q) (hε : ε ≠ 0)
    (hc : ContinuousOn F (Ioi 0))
    (hd : ∀ r : ℝ, F =O[atTop] (fun x : ℝ => x^r))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completed F Q s‖ ≤ C := by
  simpa only [mellin_profile_eq F hQ] using MellinStripBound.exists_strip_bound
    (MaassMellinProfile.profile F Q) (profile_convergent hQ hε hc hd hi) a b

/-- An exponential cusp bound and a genuine involution produce the full entire completion. -/
theorem of_exponential_decay (hQ : 0 < Q) (hε : ε^2=1)
    (hc : ContinuousOn F (Ioi 0)) {c : ℝ} (hcpos : 0 < c)
    (hd : F =O[atTop] (fun x : ℝ => Real.exp (-c*x)))
    (hi : ∀ y : ℝ, 0 < y → F (1/(Q^2*y)) = ε*F y) :
    (∀ s : ℂ, IntegrableOn (fun y : ℝ => F y*(y : ℂ)^(s-3/2)) (Ioi 0)) ∧
    Differentiable ℂ (completed F Q) ∧
    (∀ s : ℂ, completed F Q (1-s) = ε*completed F Q s) ∧
    (∀ a b : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completed F Q s‖ ≤ C) := by
  have hε0 : ε ≠ 0 := by intro he; simp [he] at hε
  have hd' := MaassMellinProfile.rapid_of_exp hcpos hd
  exact ⟨integrable hQ hε0 hc hd' hi, differentiable hQ hε0 hc hd' hi,
    functional_equation hQ hε0 hc hd' hi, exists_strip_bound hQ hε0 hc hd' hi⟩

end DirichletWeylBound.MaassMellinCompletion
