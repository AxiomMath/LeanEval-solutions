module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactAdjoint
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPointwiseUnitarity
open Classical Complex Filter Topology AllCuspLogPackets AllCuspCompactAdjoint
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A genuine strict compact smooth amplitude is one at each chosen positive frequency. -/
lemma exists_amplitude {t : ℝ} (ht : 0<t) :
    ∃ g : StrictPositiveSmoothL2.space,g.val.val t=1 := by
  obtain ⟨f,hs,hc,hf,_,he⟩ := exists_contDiff_tsupport_subset (n:=⊤) (isOpen_Ioi.mem_nhds (show t∈Set.Ioi (0:ℝ) from ht))
  refine ⟨⟨CompactSmoothL2Tests.ofReal f hf hc,?_⟩,?_⟩
  · change closure {x | (f x:ℂ)≠0}⊆Set.Ioi (0:ℝ)
    simpa only [tsupport,Function.support,Complex.ofReal_ne_zero] using hs
  · change (f t:ℂ)=1
    rw [he,Complex.ofReal_one]

lemma product_positive_of_norm_preserving (hχ : χ^2≠1)
    (hn : ∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖)
    {t : ℝ} (ht : 0<t) : AllCuspBoundaryMatrix.matrix χ t*AllCuspBoundaryMatrix.matrix χ (-t)=1 := by
  obtain ⟨b,hb⟩ := exists_amplitude ht
  ext i j
  let g : SingularCusp χ→StrictPositiveSmoothL2.space := Pi.single j b
  have he := congrArg (fun f : SingularCusp χ→StrictPositiveSmoothL2.space=>(f i).val.val t)
    (backscattered_scattered_of_norm_preserving χ hχ hn g)
  have hg (l : SingularCusp χ) : (g l).val.val t=if l=j then 1 else 0 := by
    by_cases hl : l=j
    · subst l
      simpa only [g,Pi.single_eq_same,ite_true] using hb
    · simp only [g,Pi.single_eq_of_ne hl,ite_false,hl]
      rfl
  simp only [backscattered_apply,AllCuspStrictPositiveData.scattered_apply,hg,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  simpa only [Matrix.mul_apply,Matrix.one_apply] using he

lemma continuous_matrix : Continuous (AllCuspBoundaryMatrix.matrix χ) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (AllCuspScatteredCompact.smooth_matrix χ i j).continuous

/-- Exact finite-matrix consequence of norm preservation of the actual original L2 operator.
This implication does not assert its premise; the actual compact wave identity must supply it. -/
lemma product_of_norm_preserving (hχ : χ^2≠1)
    (hn : ∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖)
    (t : ℝ) : AllCuspBoundaryMatrix.matrix χ t*AllCuspBoundaryMatrix.matrix χ (-t)=1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := product_positive_of_norm_preserving χ hχ hn (neg_pos.mpr ht)
    rw [neg_neg] at h
    exact _root_.mul_eq_one_comm.mp h
  · have hs : Tendsto (fun n : ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hl := ((continuous_matrix χ).continuousAt.tendsto.comp hs).mul
      ((continuous_matrix χ).continuousAt.tendsto.comp hs.neg)
    have he (n : ℕ) : AllCuspBoundaryMatrix.matrix χ (1/((n:ℝ)+1))*
        AllCuspBoundaryMatrix.matrix χ (-(1/((n:ℝ)+1)))=1 :=
      product_positive_of_norm_preserving χ hχ hn (by positivity)
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(he n).symm)))
  · exact product_positive_of_norm_preserving χ hχ hn ht

end DirichletWeylBound.AllCuspPointwiseUnitarity
