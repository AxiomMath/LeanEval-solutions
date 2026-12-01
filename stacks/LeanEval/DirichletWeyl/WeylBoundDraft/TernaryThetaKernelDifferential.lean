module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetZDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaKernelDifferential
open Complex Filter UpperHalfPlane
open TernaryThetaCosetKernel TernaryThetaDiscriminant TernaryThetaSummandDifferential

/-- The literal weight-k Laplacian, using ordinary positive-height coordinates. -/
def weightedDelta (k : ℝ) (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  weightLap k (fun u v => F (UpperHalfPlane.ofComplex (⟨u,v⟩ : ℂ))) τ.re τ.im

lemma weightLap_congr (k : ℝ) {F G : ℝ → ℝ → ℂ}
    (he : ∀ u v, 0 < v → F u v = G u v) (u v : ℝ) (hv : 0 < v) :
    weightLap k F u v = weightLap k G u v := by
  have hx : (fun t => F t v) = fun t => G t v := funext (fun t => he t v hv)
  have hy : (fun t => F u t) =ᶠ[nhds v] fun t => G u t := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
    exact he u t ht
  unfold weightLap
  rw [hx,hy.deriv_eq,hy.deriv.deriv_eq]

lemma weightedDelta_eq (k : ℝ) (F : ℍ → ℂ) (f : ℝ → ℝ → ℂ)
    (hf : ∀ z : ℍ, F z = f z.re z.im) (τ : ℍ) :
    weightedDelta k F τ = weightLap k f τ.re τ.im := by
  apply weightLap_congr k _ τ.re τ.im τ.im_pos
  intro u v hv
  have h := hf (⟨(⟨u,v⟩ : ℂ),hv⟩ : ℍ)
  simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨u,v⟩ : ℂ)) hv,UpperHalfPlane.re,UpperHalfPlane.im] using h

/-- Genuine intertwining of the actual infinite coset kernel in the frozen geometric convention. -/
theorem intertwining (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    CompactQuotientGreen.Delta (fun p => normalized N r p τ) z =
      4 * weightedDelta (1/2) (fun t => normalized N r z t) τ := by
  rw [TernaryThetaCosetZDifferential.Delta_eq_tsum]
  calc
    _ = ∑' w, 4 * weightLap (1/2)
        (fun u v => kernel (2*Real.pi) z.re z.im u v (point N r w)) τ.re τ.im := by
      apply tsum_congr
      intro w
      exact TernaryThetaSummandDifferential.intertwining (2*Real.pi) z.re z.im τ.re τ.im
        (point N r w) z.im_pos τ.im_pos
    _ = 4 * weightLap (1/2)
        (TernaryThetaCosetTauDifferential.normalizedJet
          (PlaneJetSeries.sumJet (TernaryThetaCosetTauRegularity.jet N r z))) τ.re τ.im := by
      rw [tsum_mul_left,TernaryThetaCosetTauDifferential.weightLap_eq_tsum]
    _ = _ := by
      congr 1
      exact (weightedDelta_eq (1/2) (fun t => normalized N r z t) _
        (fun t => (TernaryThetaCosetTauDifferential.normalizedJet_eq_normalized N r z t).symm) τ).symm

end DirichletWeylBound.TernaryThetaKernelDifferential
