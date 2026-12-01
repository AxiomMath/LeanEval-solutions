module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScalingTransition
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicMeanTranslation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroModeClosed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalAllCuspZeroMode
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CongruenceSubgroup KloostermanCosets CuspNebentypus CuspTailEnergy CuspScaling
open Matrix.SpecialLinearGroup EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]

/-- Actual slices of an equivariant function have period one at every singular cusp. -/
theorem slice_periodic (χ : DirichletCharacter ℂ q) {F : ℍ → ℂ}
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (slice (q := q) F σ y) 1 := by
  intro x
  have he : ofComplex (⟨x+1,y⟩:ℂ) = (1:ℝ) +ᵥ ofComplex (⟨x,y⟩:ℂ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x+1,y⟩:ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,Complex.ext_iff,add_comm]
  unfold slice
  rw [he]
  exact CuspCoordinateAutomorphy.periodic χ hF σ hs _

/-- The unchanged atlas AE zero-mode condition implies the actual zero-mode condition at EVERY integral singular cusp. -/
theorem of_automorphic (χ : DirichletCharacter ℂ q) {F : ℍ → ℂ}
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hzero : AEZeroMode χ F) (σ : KloostermanCosets.SL2) (hs : Singular χ σ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (slice (q := q) F σ y) (Set.Ico (0:ℝ) 1) ∧
      (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F σ y x) = 0 := by
  obtain ⟨i,g,hg⟩ := CuspCompactCore.integral_cusp_complete (q := q) σ
  have hi := CuspIntegralTransition.singular χ (RationalCuspAtlas.matrix i) σ g hg hs
  obtain ⟨a,ha⟩ := CuspScalingTransition.exists_slice_shift χ hF (RationalCuspAtlas.matrix i) σ g hg
  filter_upwards [hzero i hi,ae_restrict_mem measurableSet_Ioi] with y hy hyp
  have hp := slice_periodic χ hF (RationalCuspAtlas.matrix i) hi hyp
  have he : slice (q := q) F σ y = fun x => nebentypus χ g * slice (q := q) F (RationalCuspAtlas.matrix i) y (x+a) :=
    funext (ha y hyp)
  rw [he]
  refine ⟨(PeriodicMeanTranslation.integrable hp hy.1 a).const_mul _,?_⟩
  rw [integral_const_mul,PeriodicMeanTranslation.integral hp,hy.2,mul_zero]

/-- Every original cuspidal L² vector has AE vanishing mean at every genuine integral singular cusp,
without an eigenvector, smoothness, or PDE assumption. -/
theorem original (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) (σ : KloostermanCosets.SL2) (hs : Singular χ σ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (slice (q := q) (representative χ f) σ y) (Set.Ico (0:ℝ) 1) ∧
      (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) (representative χ f) σ y x) = 0 := by
  apply of_automorphic χ _ hf σ hs
  intro g z
  rw [← gamma0Projection_smul,representative_automorphic,character_projection]

end DirichletWeylBound.OriginalAllCuspZeroMode
