module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexPowerCompactBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalLine

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinCompactFull
open Complex Set EisensteinContinuation EisensteinCoefficientUniform
open EisensteinNonzeroContinuation EisensteinContinuedLaplacian
open EisensteinCriticalDomain EisensteinCriticalLine EisensteinRegularizedContinuation
variable {q : ℕ} [NeZero q]

lemma nonzero_bound (χ : DirichletCharacter ℂ q) {S : Set ℂ} (hS : IsCompact S)
    (hpre : ContinuousOn (prefactor χ) S) {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ p : ℝ × ℝ, p.2∈Icc a b → ‖nonzeroPart χ s p‖≤B := by
  obtain ⟨M,hM,hbound⟩ := EisensteinFourierJetBounds.compact_majorant χ hS hpre (b:=b) ha
  refine ⟨max (∑' n, M n) 0,le_max_right _ _,?_⟩
  intro s hs p hp
  rw [nonzeroPart_eq_sumJet χ s p (ha.trans_le hp.1)]
  have hsum := summable_norm_jet χ s 0 p (ha.trans_le hp.1)
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum
    (fun n => hbound n s hs p hp 0) hM).trans (le_max_left _ _))

/-- Three-term bounds preserve the scattering term rather than discarding it. -/
lemma combination_bound (χ : DirichletCharacter ℂ q) {S : Set ℂ} (hS : IsCompact S)
    (hpre : ContinuousOn (prefactor χ) S) (f g h : ℂ → ℂ)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hh : ContinuousOn h S)
    {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ p : ℝ × ℝ, p.2∈Icc a b →
      ‖f s*(p.2:ℂ)^s + g s*(p.2:ℂ)^(1-s) + h s*nonzeroPart χ s p‖≤B := by
  obtain ⟨A,hA,hAb⟩ := ComplexPowerCompactBand.bound hS (b:=b) ha
  obtain ⟨B,hB,hBb⟩ := ComplexPowerCompactBand.bound
    (hS.image (show Continuous (fun s : ℂ => 1-s) by fun_prop)) (b:=b) ha
  obtain ⟨C,hC,hCb⟩ := nonzero_bound χ hS hpre (b:=b) ha
  obtain ⟨F,hF⟩ := hS.exists_bound_of_continuousOn hf
  obtain ⟨G,hG⟩ := hS.exists_bound_of_continuousOn hg
  obtain ⟨H,hH⟩ := hS.exists_bound_of_continuousOn hh
  refine ⟨max F 0*A + max G 0*B + max H 0*C,by positivity,?_⟩
  intro s hs p hp
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_mul ((hF s hs).trans (le_max_left _ _)) (hAb s hs p.2 hp)
      (norm_nonneg _) (le_max_right _ _))
      (mul_le_mul ((hG s hs).trans (le_max_left _ _)) (hBb (1-s) ⟨s,hs,rfl⟩ p.2 hp)
        (norm_nonneg _) (le_max_right _ _))
  · rw [norm_mul]
    exact mul_le_mul ((hH s hs).trans (le_max_left _ _)) (hCb s hs p hp)
      (norm_nonneg _) (le_max_right _ _)

lemma good_bound (χ : DirichletCharacter ℂ q) {S : Set ℂ} (hS : IsCompact S)
    (hSD : S ⊆ goodDomain χ) {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ p : ℝ × ℝ, p.2∈Icc a b → ‖continuedE χ s p‖≤B := by
  have hg : ContinuousOn (fun s => scatteringFactor χ s * riemannZeta (2*s-1)) S := by
    intro s hs
    have hz : 2*s-1≠1 := by intro h; apply (hSD hs).2.1; linear_combination h/2
    exact (((differentiableAt_scatteringFactor_good χ (hSD hs)).mul
      ((differentiableAt_riemannZeta hz).comp s
        (((differentiableAt_const (2:ℂ)).mul differentiableAt_id).sub_const _))).continuousAt).continuousWithinAt
  obtain ⟨B,hB,hbound⟩ := combination_bound χ hS ((continuousOn_prefactor_good χ).mono hSD)
    (fun _ => 1) (fun s => scatteringFactor χ s * riemannZeta (2*s-1)) (fun _ => 1)
    continuousOn_const hg continuousOn_const (b:=b) ha
  refine ⟨B,hB,fun s hs p hp => ?_⟩
  have he : continuedE χ s p = 1*(p.2:ℂ)^s +
      (scatteringFactor χ s * riemannZeta (2*s-1))*(p.2:ℂ)^(1-s) +
      1*nonzeroPart χ s p := by
    unfold continuedE constantTerm
    ring
  rw [he]
  exact hbound s hs p hp

lemma regularized_bound (χ : DirichletCharacter ℂ q) {S : Set ℂ} (hS : IsCompact S)
    (hSD : S ⊆ spectralDomain) {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ p : ℝ × ℝ, p.2∈Icc a b → ‖regularizedE χ s p‖≤B := by
  have hg : ContinuousOn (fun s => scatteringFactor χ s * EisensteinZetaRegularization.shiftedZeta s) S := by
    intro s hs
    exact (((differentiableAt_scatteringFactor χ (hSD hs)).mul
      (EisensteinZetaRegularization.differentiable_shiftedZeta s)).continuousAt).continuousWithinAt
  obtain ⟨B,hB,hbound⟩ := combination_bound χ hS ((continuousOn_prefactor χ).mono hSD)
    (fun s => s-1) (fun s => scatteringFactor χ s * EisensteinZetaRegularization.shiftedZeta s)
    (fun s => s-1) (by fun_prop) hg (by fun_prop) (b:=b) ha
  refine ⟨B,hB,fun s hs p hp => ?_⟩
  have he : regularizedE χ s p = (s-1)*(p.2:ℂ)^s +
      (scatteringFactor χ s * EisensteinZetaRegularization.shiftedZeta s)*(p.2:ℂ)^(1-s) +
      (s-1)*nonzeroPart χ s p := by
    unfold regularizedE
    ring
  rw [he]
  exact hbound s hs p hp

end DirichletWeylBound.EisensteinCompactFull
