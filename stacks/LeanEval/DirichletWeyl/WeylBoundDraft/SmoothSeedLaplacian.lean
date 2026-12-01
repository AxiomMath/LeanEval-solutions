module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TransportedSmoothSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SmoothSeedLaplacian
open WeightedGradientL2 CompactEuclideanGreen CompactPoincareSeries
open CompactPoincareLaplacian UpperHalfPlane
open scoped ContDiff

/-- The literal hyperbolic Laplacian is again an original compact smooth seed. -/
def lap (φ : SmoothSeed) : SmoothSeed :=
  ⟨hypLap φ.val, support_hypLap φ.property.1, smooth_hypLap φ.property.2⟩

lemma lap_add (φ ψ : SmoothSeed) : lap (φ+ψ) = lap φ + lap ψ := by
  apply Subtype.ext
  funext z
  have h := hypLap_sum Finset.univ (fun b : Bool => if b then φ.val else ψ.val)
    (z := z) (by
      intro b hb
      cases b
      · exact (ψ.property.2.of_le (by simp)).contDiffAt
      · exact (φ.property.2.of_le (by simp)).contDiffAt)
  change hypLap (fun w => φ.val w + ψ.val w) z = hypLap φ.val z + hypLap ψ.val z
  simpa [add_comm] using h

lemma lap_smul (c : ℂ) (φ : SmoothSeed) : lap (c • φ) = c • lap φ := by
  apply Subtype.ext
  funext z
  exact LaplacianProduct.hypLap_const_mul (φ.property.2.of_le (by simp)).contDiffAt c

/-- Linear compact-seed Laplacian, retaining its literal differential expression. -/
def linear : SmoothSeed →ₗ[ℂ] SmoothSeed where
  toFun := lap
  map_add' := lap_add
  map_smul' := lap_smul

lemma lap_transport (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed) :
    lap (TransportedSmoothSeed.seed g hg φ) = TransportedSmoothSeed.seed g hg (lap φ) := by
  apply Subtype.ext
  funext z
  by_cases hz : 0 < z.im
  · exact (TransportedSmoothSeed.hypLap_seed g hg φ ⟨z,hz⟩).trans
      (TransportedSmoothSeed.seed_coe g hg (lap φ) ⟨z,hz⟩).symm
  · have ha : (lap (TransportedSmoothSeed.seed g hg φ)).val z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hz ((lap (TransportedSmoothSeed.seed g hg φ)).property.1.2 h)
    have hb : (TransportedSmoothSeed.seed g hg (lap φ)).val z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hz ((TransportedSmoothSeed.seed g hg (lap φ)).property.1.2 h)
    exact ha.trans hb.symm

lemma value_lap {q : ℕ} (ρ : HyperbolicQuotient.effectiveGamma0 q →* ℂ)
    (hρ : ∀ g, ‖ρ g‖ = 1) (φ : SmoothSeed) : value ρ hρ (lap φ) = lapValue ρ hρ φ := rfl

end DirichletWeylBound.SmoothSeedLaplacian
