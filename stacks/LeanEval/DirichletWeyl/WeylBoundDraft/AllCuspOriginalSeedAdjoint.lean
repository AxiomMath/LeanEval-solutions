module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOriginalSeedPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHalfLineTestIdentification

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOriginalSeedAdjoint
open Classical Complex Set MeasureTheory AllCuspLogPackets WeightedGradientL2
open AllCuspOriginalSeedPairing AllCuspPositiveL2Projection
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def coefficient (j : SingularCusp χ) (φ : SmoothSeed) (t : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi):ℂ)⁻¹*conj (AllCuspColumnSeedPair.pair χ j φ (EisensteinCriticalDomain.criticalPoint t))

lemma continuousOn_coefficient (j : SingularCusp χ) (φ : SmoothSeed) :
    ContinuousOn (coefficient χ j φ) (Ioi (0:ℝ)) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hp := (AllCuspCriticalColumnPair.analyticAt_pair χ j φ t (ne_of_gt ht)).continuousAt.comp
    (f:=EisensteinCriticalDomain.criticalPoint) (x:=t) (by unfold EisensteinCriticalDomain.criticalPoint;fun_prop)
  exact (Complex.continuous_conj.continuousAt.comp hp).const_mul _

lemma inner_single (F : AllCuspPositiveL2Data.H χ) (j : SingularCusp χ) (a : StrictPositiveSmoothL2.space) :
    inner ℂ (AllCuspStrictPositiveData.data χ (Pi.single j a)) F=
      inner ℂ (StrictPositiveSmoothL2.data a).val (F j).val := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single j]
  · simp only [AllCuspStrictPositiveData.data_apply,Pi.single_eq_same]
    rfl
  · intro i _ hij
    simp only [AllCuspStrictPositiveData.data_apply,Pi.single_eq_of_ne hij, map_zero,inner_zero_left]
  · simp

lemma inner_single_isometry (hχ : χ^2≠1) (φ : SmoothSeed) (j : SingularCusp χ)
    (a : StrictPositiveSmoothL2.space) :
    inner ℂ (original χ φ) (AllCuspPositiveL2Isometry.isometry χ hχ (AllCuspStrictPositiveData.data χ (Pi.single j a)))=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹*(∫t : ℝ,a.val.val t*
        AllCuspColumnSeedPair.pair χ j φ (EisensteinCriticalDomain.criticalPoint t)) := by
  rw [inner_isometry χ hχ]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij]
    simp
  · simp

lemma inner_adjoint_test (hχ : χ^2≠1) (φ : SmoothSeed) (j : SingularCusp χ)
    (a : StrictPositiveSmoothL2.space) :
    inner ℂ (StrictPositiveSmoothL2.data a).val ((restriction χ hχ (original χ φ)) j).val=
      ∫t : ℝ,conj (a.val.val t)*coefficient χ j φ t := by
  have he := congrArg conj (inner_single_isometry χ hχ φ j a)
  rw [inner_conj_symm,←AllCuspNegativeProjection.inner_restriction_right,inner_single] at he
  rw [map_mul,map_inv₀,conj_ofReal,←integral_conj] at he
  rw [he,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [map_mul,coefficient]
  ring

/-- The literal original positive-channel adjoint has exactly the conjugated compact seed-column
coefficient on the true positive half-line. No L2 integrability of the proposed formula is assumed. -/
lemma adjoint_ae_positive (hχ : χ^2≠1) (φ : SmoothSeed) (j : SingularCusp χ) :
    ∀ᵐ t ∂volume,0<t→((restriction χ hχ (original χ φ)) j).val t=coefficient χ j φ t :=
  PositiveHalfLineTestIdentification.ae_eq _ (continuousOn_coefficient χ j φ)
    (inner_adjoint_test χ hχ φ j)

lemma adjoint_ae (hχ : χ^2≠1) (φ : SmoothSeed) (j : SingularCusp χ) :
    (((restriction χ hχ (original χ φ)) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then coefficient χ j φ t else 0 := by
  filter_upwards [adjoint_ae_positive χ hχ φ j,PositiveHalfLineL2.zero_nonpositive ((restriction χ hχ (original χ φ)) j)] with t hp hn
  by_cases ht : 0<t
  · rw [ite_eq_left ht,hp ht]
  · rw [ite_eq_right ht,hn (le_of_not_gt ht)]

/-- Square integrability follows from the identified actual adjoint vector. -/
lemma memLp_coefficient (hχ : χ^2≠1) (φ : SmoothSeed) (j : SingularCusp χ) :
    MemLp (fun t=>if 0<t then coefficient χ j φ t else 0) 2 volume :=
  (memLp_congr_ae (adjoint_ae χ hχ φ j)).mp (Lp.memLp ((restriction χ hχ (original χ φ)) j).val)

end DirichletWeylBound.AllCuspOriginalSeedAdjoint
