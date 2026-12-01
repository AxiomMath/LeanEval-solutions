module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEigenFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMeanClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakSecondOrderRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveWeakEquation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalRegularFourierModes
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open CuspNebentypus CuspFourierMode CompactPositiveTest Set
open scoped ContDiff
variable {q : ℕ} [NeZero q]

def potential (lam : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  ((4 * Real.pi^2 * (n:ℝ)^2 - lam/y^2 : ℝ) : ℂ)

theorem continuousOn_potential (lam : ℝ) (n : ℤ) :
    ContinuousOn (potential lam n) (Ioi 0) := by
  unfold potential
  exact Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
      (fun y hy => pow_ne_zero 2 (ne_of_gt hy))))

/-- The unchanged negative-phase mode satisfies the full-line real-test weak equation. -/
theorem weak_real (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℝ) (hη : Good η) :
    (∫ y, deriv (deriv η) y • mode χ u.val σ n y) =
      ∫ y, η y • (potential lam n y * mode χ u.val σ n y) := by
  have ht : tsupport (fun y => (η y : ℂ)) = tsupport η := by
    change closure {x | (η x : ℂ) ≠ 0} = closure {x | η x ≠ 0}
    congr 1
    ext x
    simp
  have hc : HasCompactSupport (fun y => (η y : ℂ)) := by
    change IsCompact (tsupport (fun y => (η y : ℂ)))
    rw [ht]
    exact hη.2.1
  have h := OriginalEigenFourierModes.weak_bessel χ u lam he σ hs n
    (fun y => (η y : ℂ)) hc (ht ▸ hη.2.2) (Complex.ofRealCLM.contDiff.comp hη.1)
  rw [OriginalMeanClassification.real_second η hη.1] at h
  have h1 : (fun y => mode χ u.val σ n y * ((deriv (deriv η) y : ℝ) : ℂ)) =
      fun y => deriv (deriv η) y • mode χ u.val σ n y := by
    funext y
    simp only [Complex.real_smul, mul_comm]
  have h2 : (fun y => ((lam/y^2-4*Real.pi^2*(n:ℝ)^2:ℝ):ℂ) *
      mode χ u.val σ n y * (η y : ℂ)) =
      fun y => -(η y • (potential lam n y * mode χ u.val σ n y)) := by
    funext y
    simp only [potential, Complex.real_smul]
    push_cast
    ring
  rw [h1,h2,integral_neg] at h
  have hd := PrimitiveWeakEquation.derivative_good (PrimitiveWeakEquation.derivative_good hη)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hd.2.2 hm)), zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hη.2.2 hm)), zero_smul])] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

/-- Every actual original eigenvector mode has a C² representative solving its exact Bessel ODE. -/
theorem exists_classical (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ) :
    ∃ f : ℝ → ℂ, ContDiffOn ℝ 2 f (Ioi 0) ∧
      mode χ u.val σ n =ᵐ[volume.restrict (Ioi (0:ℝ))] f ∧
      ∀ y : ℝ, 0 < y → HasDerivAt (deriv f) (potential lam n y * f y) y :=
  WeakSecondOrderRegularity.exists_classical (locallyIntegrableOn_mode χ u.val σ n)
    (continuousOn_potential lam n) (weak_real χ u lam he σ hs n)

end DirichletWeylBound.OriginalRegularFourierModes
