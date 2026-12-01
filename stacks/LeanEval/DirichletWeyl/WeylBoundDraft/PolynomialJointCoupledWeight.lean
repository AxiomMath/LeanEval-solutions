module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialParameterJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointCoupledWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PolynomialJointCoupledWeight
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination CompactCoupledWeight JointCoupledWeight
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem family_jets {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    {d : ℝ} (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → PolynomialCoupledJets.JetsOn (Ici a) B) {K : Set H} (hK : IsCompact K) :
    PolynomialCoupledJets.JetsOn K (family φ χ d c s B) := by
  let f1 := fun p => firstVariable q (positivePoint φ.lower (s p))
  let f2 := fun p => secondVariable q d (positivePoint φ.lower (s p))
  let f3 := fun p => besselArgument (c p) (positivePoint φ.lower (s p))
  have hs1 := (contDiff_extended_first q φ.lower).comp hs
  have hs2 := (contDiff_extended_second q d φ.lower).comp hs
  have hs3 := contDiff_bessel_comp φ hc hs hp
  have hp1 : ∀ p, 0 < f1 p := fun p => firstVariable_pos (positivePoint_pos φ.lower_pos (s p))
  have hp2 : ∀ p, 0 < f2 p := fun p => secondVariable_pos hd (positivePoint_pos φ.lower_pos (s p))
  have hp3 : ∀ p, 0 < f3 p := fun p => besselArgument_pos (hp p) (positivePoint_pos φ.lower_pos (s p))
  have hv1 (t : ℝ) : ContDiff ℝ ∞ (fun p => GL2AFEWeight.weight χ 1 t (f1 p)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t).comp_contDiff hs1 hp1
  have hv2 (t : ℝ) : ContDiff ℝ ∞ (fun p => GL2AFEWeight.weight χ 2 t (f2 p)) :=
    (GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t).comp_contDiff hs2 hp2
  have hv3 (t : ℝ) : ContDiff ℝ ∞ (fun p => B t (f3 p)) := (hB t).comp_contDiff hs3 hp3
  have hb1 := PolynomialParameterJets.comp hK hs1 hp1
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 1 (by norm_num) t)
    (fun a ha => PolynomialCoupledJets.weight χ 1 (by norm_num) ha)
  have hb2 := PolynomialParameterJets.comp hK hs2 hp2
    (fun t => GL2AFEWeightDerivative.contDiffOn_weight χ 2 (by norm_num) t)
    (fun a ha => PolynomialCoupledJets.weight χ 2 (by norm_num) ha)
  have hb3 := PolynomialParameterJets.comp hK hs3 hp3 hB hb
  have hsC : ContDiff ℝ ∞ (fun p => (φ.value (s p) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (φ.smooth.comp hs)
  have hh := PolynomialParameterJets.mul (fun _ => hsC)
    (fun t => (hv1 t |>.mul (hv2 t)).mul (hv3 t)) (PolynomialCoupledJets.fixed hK hsC)
    (PolynomialParameterJets.mul (fun t => (hv1 t).mul (hv2 t)) hv3
      (PolynomialParameterJets.mul hv1 hv2 hb1 hb2) hb3)
  change PolynomialCoupledJets.JetsOn K (fun t => family φ χ d c s B t)
  simp_rw [family_eq_extended]
  exact hh

end DirichletWeylBound.PolynomialJointCoupledWeight
