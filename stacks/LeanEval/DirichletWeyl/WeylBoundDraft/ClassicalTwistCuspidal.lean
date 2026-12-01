module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalGaussTwist

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClassicalTwistCuspidal
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CuspTailEnergy CuspNebentypus EffectiveNebentypus HyperbolicQuotient KloostermanCosets
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc

lemma level (g : CongruenceSubgroup.Gamma0 (q*q)) (z : ℍ) :
    OriginalGaussTwist.function χ u lam he (g•z)=OriginalGaussTwist.function χ u lam he z :=
  GaussTwistLevel.invariant χ _ (FrickeSmoothRepresentative.automorphic χ u lam he hc) g z

lemma automorphic (g : effectiveGamma0 (q*q)) (z : ℍ) :
    OriginalGaussTwist.function χ u lam he (g•z)=
      character (1 : DirichletCharacter ℂ (q*q)) g*OriginalGaussTwist.function χ u lam he z := by
  obtain ⟨γ,rfl⟩ := gamma0Projection_surjective (q*q) g
  rw [gamma0Projection_smul,character_projection,ClassicalTwistCuspMeans.trivial_nebentypus,one_mul]
  exact level χ u lam he hc γ z

lemma cusp_vector : (ClassicalTwistL2.actual χ u lam he hc).toLp
    (OriginalGaussTwist.function χ u lam he)∈
      CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)) := by
  rw [CuspidalZeroModeClosed.mem_closed_iff]
  exact (mem_iff_representative _ _ (OriginalGaussTwist.continuous χ u lam he).measurable
    (automorphic χ u lam he hc) (ClassicalTwistL2.actual χ u lam he hc)).mpr
    (ClassicalTwistCuspMeans.actual_zero_modes χ u lam he hc)

omit hc [NeZero q] in
lemma singular (σ : KloostermanCosets.SL2) : Singular (1 : DirichletCharacter ℂ (q*q)) σ := by
  intro g _
  exact ClassicalTwistCuspMeans.trivial_nebentypus g

lemma all_cusp_ae (σ : KloostermanCosets.SL2) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ y) (Set.Ico (0:ℝ) 1) ∧
      (∫x in Set.Ico (0:ℝ) 1,slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ y x)=0 := by
  apply OriginalAllCuspZeroMode.of_automorphic (1 : DirichletCharacter ℂ (q*q)) _
    (ClassicalTwistCuspMeans.actual_zero_modes χ u lam he hc) σ (singular σ)
  intro g z
  rw [ClassicalTwistCuspMeans.trivial_nebentypus,one_mul]
  exact level χ u lam he hc g z

/-- Actual horizontal means vanish at every positive height at every integral cusp. -/
lemma all_cusp_mean (σ : KloostermanCosets.SL2) {y : ℝ} (hy : 0<y) :
    (∫x in Set.Ico (0:ℝ) 1,slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ y x)=0 := by
  let F : ℍ→ℂ := fun z => OriginalGaussTwist.function χ u lam he (CuspScaling.scaling (q*q) σ•z)
  have hF : Continuous F := (OriginalGaussTwist.continuous χ u lam he).comp (continuous_const_smul _)
  have hz : SmoothInfinityCoefficient.coefficient F 0=ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
    filter_upwards [all_cusp_ae χ u lam he hc σ] with v hv
    simpa only [SmoothInfinityCoefficient.coefficient,UnitIntervalFourier.coeff,CuspFourierPhase.phase,
      CuspFourierPhase.frequency,neg_zero,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,F,
      slice,Pi.zero_apply] using hv.2
  have hh := Measure.eqOn_of_ae_eq hz (SmoothInfinityCoefficient.continuousOn F hF 0) continuousOn_const
    (by simpa only [isOpen_Ioi.interior_eq] using
      (subset_closure : Set.Ioi (0:ℝ) ⊆ closure (Set.Ioi 0))) hy
  simpa only [SmoothInfinityCoefficient.coefficient,UnitIntervalFourier.coeff,CuspFourierPhase.phase,
    CuspFourierPhase.frequency,neg_zero,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,F,
    slice,Pi.zero_apply] using hh

end DirichletWeylBound.ClassicalTwistCuspidal
