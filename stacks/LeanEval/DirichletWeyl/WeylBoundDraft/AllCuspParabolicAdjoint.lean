module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspParabolicPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOriginalSeedAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspParabolicAdjoint
open Classical Complex Set MeasureTheory AllCuspLogPackets WeightedGradientL2
open AllCuspParabolicPairing AllCuspOriginalSeedAdjoint AllCuspPositiveL2Projection
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def coefficient (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi):ℂ)⁻¹*conj (AllCuspParabolicColumnPair.pair χ j n φ (EisensteinCriticalDomain.criticalPoint t))

lemma continuousOn_coefficient (j : SingularCusp χ) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) :
    ContinuousOn (coefficient χ j n φ) (Ioi (0:ℝ)) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hp := AllCuspParabolicColumnPair.continuousAt_pair χ j n φ hφ hlo hs t (ne_of_gt ht)
  exact (Complex.continuous_conj.continuousAt.comp hp).const_mul _

lemma inner_single_isometry (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ)
    (a : StrictPositiveSmoothL2.space) :
    inner ℂ (PoincareDomainL2.value χ n φ hφ hlo hs) (AllCuspPositiveL2Isometry.isometry χ hχ (AllCuspStrictPositiveData.data χ (Pi.single j a)))=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹*(∫t : ℝ,a.val.val t*
        AllCuspParabolicColumnPair.pair χ j n φ (EisensteinCriticalDomain.criticalPoint t)) := by
  rw [inner_isometry χ hχ n φ hφ hlo hs]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij]
    simp
  · simp

lemma inner_adjoint_test (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ)
    (a : StrictPositiveSmoothL2.space) :
    inner ℂ (StrictPositiveSmoothL2.data a).val ((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j).val=
      ∫t : ℝ,conj (a.val.val t)*coefficient χ j n φ t := by
  have he := congrArg conj (inner_single_isometry χ hχ n φ hφ hlo hs j a)
  rw [inner_conj_symm,←AllCuspNegativeProjection.inner_restriction_right,inner_single] at he
  rw [map_mul,map_inv₀,conj_ofReal,←integral_conj] at he
  rw [he,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [map_mul,coefficient]
  ring

/-- The literal original positive-channel adjoint has exactly the conjugated compact parabolic seed-column
coefficient on the true positive half-line. No L2 integrability of the proposed formula is assumed. -/
lemma adjoint_ae_positive (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ) :
    ∀ᵐ t ∂volume,0<t→((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j).val t=coefficient χ j n φ t :=
  PositiveHalfLineTestIdentification.ae_eq _ (continuousOn_coefficient χ j n φ hφ hlo hs)
    (inner_adjoint_test χ hχ n φ hφ hlo hs j)

lemma adjoint_ae (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ) :
    (((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then coefficient χ j n φ t else 0 := by
  filter_upwards [adjoint_ae_positive χ hχ n φ hφ hlo hs j,PositiveHalfLineL2.zero_nonpositive ((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j)] with t hp hn
  by_cases ht : 0<t
  · rw [ite_eq_left ht,hp ht]
  · rw [ite_eq_right ht,hn (le_of_not_gt ht)]

/-- Square integrability follows from the identified actual adjoint vector. -/
lemma memLp_coefficient (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ) :
    MemLp (fun t=>if 0<t then coefficient χ j n φ t else 0) 2 volume :=
  (memLp_congr_ae (adjoint_ae χ hχ n φ hφ hlo hs j)).mp (Lp.memLp ((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j).val)

/-- The genuine L2 class of the explicit, positive-truncated parabolic column integral. -/
def coefficientL2 (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ) : PositiveHalfLineL2.H :=
  (memLp_coefficient χ hχ n φ hφ hlo hs j).toLp
    (fun t=>if 0<t then coefficient χ j n φ t else 0)

lemma coefficientL2_eq (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ) :
    coefficientL2 χ hχ n φ hφ hlo hs j=((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j).val := by
  apply Lp.ext
  exact (memLp_coefficient χ hχ n φ hφ hlo hs j).coeFn_toLp.trans
    (adjoint_ae χ hχ n φ hφ hlo hs j).symm

/-- The finite cusp family consists of the actual column integrals as L2 classes. -/
def data (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) : AllCuspPositiveL2Data.H χ :=
  WithLp.toLp 2 (fun j=>⟨coefficientL2 χ hχ n φ hφ hlo hs j,by
    rw [coefficientL2_eq]
    exact ((restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs)) j).property⟩)

lemma data_ae (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) (j : SingularCusp χ) :
    (((data χ hχ n φ hφ hlo hs) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then coefficient χ j n φ t else 0 :=
  (memLp_coefficient χ hχ n φ hφ hlo hs j).coeFn_toLp

lemma data_eq (hχ : χ^2≠1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi) :
    data χ hχ n φ hφ hlo hs=restriction χ hχ (PoincareDomainL2.value χ n φ hφ hlo hs) := by
  apply WithLp.ofLp_injective 2
  funext j
  apply Subtype.ext
  exact coefficientL2_eq χ hχ n φ hφ hlo hs j

end DirichletWeylBound.AllCuspParabolicAdjoint
