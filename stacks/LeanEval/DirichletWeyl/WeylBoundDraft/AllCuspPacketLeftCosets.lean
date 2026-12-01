module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeftCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeftPeriodization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPacketLeftCosets
open Classical Complex Filter Topology AllCuspLogPackets AllCuspStabilizer
open HyperbolicQuotient EffectiveNebentypus WeightedCompactPoincare AllCuspLeftCosets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def uncut (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (z : UpperHalfPlane) : ℂ :=
  (character χ a)⁻¹ *
    (Real.exp (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • z)).im/2):ℂ)*
      g.val (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • z)).im)

lemma unscale_left (j : SingularCusp χ) (a : effectiveGamma0 q) (n : ℤ) (z : UpperHalfPlane) :
    (CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • ((translation χ j n*a) • z)=
      (n:ℝ)+ᵥ ((CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • z)) := by
  rw [mul_smul]
  have h := translation_action χ j n ((CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • z))
  simpa only [smul_inv_smul] using h

lemma wterm_left (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (n : ℤ) (z : UpperHalfPlane) :
    wterm (character χ) (AllCuspComplexLogPackets.seed χ j g).val (translation χ j n*a) z=
      (HorizontalMeanPartition.cutoff
        (((CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • z)).re+n):ℂ)*uncut χ j g a z := by
  rw [wterm,CompactPoincareSeries.term,AllCuspKernelTerms.seed_formula,
    unscale_left,map_mul,character_translation,one_mul]
  simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
  unfold uncut
  rw [add_comm (n:ℝ)]
  ring

lemma left_sum (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (z : UpperHalfPlane) :
    (∑' n : ℤ,wterm (character χ) (AllCuspComplexLogPackets.seed χ j g).val (translation χ j n*a) z)=
      uncut χ j g a z := by
  simp_rw [wterm_left]
  rw [tsum_mul_right,AllCuspLeftPeriodization.sum_cutoff,one_mul]

lemma summable_terms (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    Summable (fun a : effectiveGamma0 q=>wterm (character χ) (AllCuspComplexLogPackets.seed χ j g).val a z) := by
  obtain ⟨s,hs⟩ := wfinite_locally (character χ) (AllCuspComplexLogPackets.seed χ j g).property.1 z
  exact summable_of_ne_finset_zero (fun a ha=>hs.self_of_nhds a ha)

/-- The actual finite full effective-group cutoff sum equals its true left-cusp-coset height sum.
Both the center quotient and the complete translation partition are retained exactly. -/
lemma series_eq_cosets (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    AllCuspComplexSeries.series χ j g z=
      ∑' c : AllCuspLeftCosets.Classes χ j,uncut χ j g (AllCuspLeftCosets.representative χ j c) z := by
  unfold AllCuspComplexSeries.series wseries
  rw [←(AllCuspLeftCosets.equivalence χ j).tsum_eq]
  have hs := (summable_terms χ j g z).comp_injective (AllCuspLeftCosets.equivalence χ j).injective
  change Summable (fun c : AllCuspLeftCosets.Classes χ j×ℤ=>
    wterm (character χ) (AllCuspComplexLogPackets.seed χ j g).val (AllCuspLeftCosets.equivalence χ j c) z) at hs
  rw [hs.tsum_prod]
  exact tsum_congr (fun c=>left_sum χ j g (AllCuspLeftCosets.representative χ j c) z)

end DirichletWeylBound.AllCuspPacketLeftCosets
