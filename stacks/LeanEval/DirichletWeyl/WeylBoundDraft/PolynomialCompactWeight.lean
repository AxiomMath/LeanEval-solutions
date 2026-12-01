module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialCoupledJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactCoupledWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PolynomialCompactWeight
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination CompactCoupledWeight PolynomialCoupledJets
open scoped ContDiff

theorem spatial_compact {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) B) :
    JetsOn (tsupport φ.value) (fun t => spatial φ χ t d c (B t)) := by
  let f1 := fun x => firstVariable q (CoupledPoissonDomination.positivePoint φ.lower x)
  let f2 := fun x => secondVariable q d (CoupledPoissonDomination.positivePoint φ.lower x)
  let f3 := fun x => besselArgument c (CoupledPoissonDomination.positivePoint φ.lower x)
  have hs1 := contDiff_extended_first q φ.lower
  have hs2 := contDiff_extended_second q d φ.lower
  have hs3 := contDiff_extended_bessel c φ.lower_pos
  have hp1 : ∀ x, 0 < f1 x := fun x => firstVariable_pos (positivePoint_pos φ.lower_pos x)
  have hp2 : ∀ x, 0 < f2 x := fun x => secondVariable_pos hd (positivePoint_pos φ.lower_pos x)
  have hp3 : ∀ x, 0 < f3 x := fun x => besselArgument_pos hc (positivePoint_pos φ.lower_pos x)
  have hv1 (t : ℝ) : ContDiff ℝ ∞ (fun x => GL2AFEWeight.weight χ 1 t (f1 x)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff hs1 hp1
  have hv2 (t : ℝ) : ContDiff ℝ ∞ (fun x => GL2AFEWeight.weight χ 2 t (f2 x)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff hs2 hp2
  have hv3 (t : ℝ) : ContDiff ℝ ∞ (fun x => B t (f3 x)) := (hB t).comp_contDiff hs3 hp3
  have hb1 := PolynomialCoupledJets.comp φ.compact hs1 hp1
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t)
    (fun a ha => PolynomialCoupledJets.weight χ 1 (by norm_num) ha)
  have hb2 := PolynomialCoupledJets.comp φ.compact hs2 hp2
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t)
    (fun a ha => PolynomialCoupledJets.weight χ 2 (by norm_num) ha)
  have hb3 := PolynomialCoupledJets.comp φ.compact hs3 hp3 hB hb
  have hsC : ContDiff ℝ ∞ (fun x => (φ.value x : ℂ)) := Complex.ofRealCLM.contDiff.comp φ.smooth
  have hh := PolynomialCoupledJets.mul (fun _ => hsC) (fun t => (hv1 t |>.mul (hv2 t)).mul (hv3 t))
    (PolynomialCoupledJets.fixed φ.compact hsC)
    (PolynomialCoupledJets.mul (fun t => (hv1 t).mul (hv2 t)) hv3
      (PolynomialCoupledJets.mul hv1 hv2 hb1 hb2) hb3)
  simpa only [spatial_eq_extended,f1,f2,f3] using hh

theorem spatial_all {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) B) :
    JetsOn univ (fun t => spatial φ χ t d c (B t)) := by
  intro n
  obtain ⟨C,A,hC,hh⟩ := spatial_compact φ χ hd hc B hB hb n
  refine ⟨C,A,hC,?_⟩
  intro k hk t x _
  by_cases hx : x ∈ tsupport φ.value
  · exact hh k hk t x hx
  · have he : iteratedFDeriv ℝ k (spatial φ χ t d c (B t)) x = 0 := by
      by_contra hn
      exact hx (closure_mono (spatial_support_subset φ χ t d c (B t)) (support_iteratedFDeriv_subset k hn))
    rw [he,norm_zero]
    positivity

end DirichletWeylBound.PolynomialCompactWeight
