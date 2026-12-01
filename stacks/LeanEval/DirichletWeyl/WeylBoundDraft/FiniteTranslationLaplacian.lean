module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTranslationDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTranslationLaplacian
open Complex UpperHalfPlane Filter CompactEuclideanGreen CompactQuotientGreen
open scoped ContDiff Topology

lemma translate {F : ℍ→ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (r : ℝ) (z : ℍ) :
    Delta (fun w => F (r+ᵥw)) z=Delta F (r+ᵥz) := by
  have he : coord (fun w => F (r+ᵥw)) =ᶠ[𝓝 (z:ℂ)] (fun w => coord F (w+r)) := by
    filter_upwards [upper_open.mem_nhds z.im_pos] with w hw
    exact FiniteTranslationDecay.translate_coord r hw
  change hypLap (coord (fun w => F (r+ᵥw))) z= hypLap (coord F) (r+ᵥz)
  rw [MobiusLaplacian.hypLap_congr he]
  have hz : ((r+ᵥz:ℍ):ℂ)=(z:ℂ)+r := by rw [coe_vadd];ring
  rw [hz,hypLap,hypLap]
  change (z.im:ℂ)^2*lap (coord F ∘ (fun w : ℂ => w+r)) z=_
  rw [ConformalLaplacian.lap_comp
    ((hF.of_le (by simp)).contDiffAt (upper_open.mem_nhds (by simpa [CompactPoincareSeries.upper] using z.im_pos)))
    (show ContDiffAt ℂ 2 (fun w : ℂ => w+r) z from (contDiff_id.add contDiff_const).contDiffAt)]
  simp

lemma finite {ι : Type*} [Fintype ι] (w : ι→ℂ) (r : ι→ℝ) {F : ℍ→ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (z : ℍ) :
    Delta (FiniteTranslationDecay.value w r F) z=∑a,w a*Delta F (r a+ᵥz) := by
  have hs (a : ι) : ContDiffAt ℝ 2 (coord (fun z => F (r a+ᵥz))) z :=
    ((FiniteTranslationDecay.smooth_translate hF (r a)).of_le (by simp)).contDiffAt
      (upper_open.mem_nhds z.im_pos)
  change hypLap (fun z => ∑a,w a*coord (fun z => F (r a+ᵥz)) z) z=_
  rw [CompactPoincareLaplacian.hypLap_sum _ _ (fun a _ => contDiffAt_const.mul (hs a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [LaplacianProduct.hypLap_const_mul (hs a)]
  exact congrArg (w a*·) (translate hF (r a) z)

lemma eigen {ι : Type*} [Fintype ι] (w : ι→ℂ) (r : ι→ℝ) {F : ℍ→ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (lam : ℂ)
    (he : ∀z,Delta F z=lam*F z) (z : ℍ) :
    Delta (FiniteTranslationDecay.value w r F) z=lam*FiniteTranslationDecay.value w r F z := by
  rw [finite w r hF]
  simp only [he,FiniteTranslationDecay.value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end DirichletWeylBound.FiniteTranslationLaplacian
