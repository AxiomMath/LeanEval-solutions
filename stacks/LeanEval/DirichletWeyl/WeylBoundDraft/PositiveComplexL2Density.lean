module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveComplexL2Tests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Covering.Besicovitch

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveComplexL2Density
open Set MeasureTheory PositiveComplexL2Tests
open scoped ComplexConjugate ContDiff

/-- Every actual positive-axis L² class is locally integrable in the open half-line. -/
lemma locallyIntegrableOn (F : H) : LocallyIntegrableOn (fun x => F x) (Ioi (0:ℝ)) :=
  locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp F).locallyIntegrable (by norm_num))

/-- The scalar product with a real compact positive test is its genuine distribution pairing. -/
lemma inner_ofReal (F : H) (φ : ℝ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi (0:ℝ)) :
    inner ℂ (toLp (ofReal φ hφ hc hs)) F = ∫ x, φ x • F x := by
  rw [L2.inner_def]
  calc
    _ = ∫ x in Ioi (0:ℝ), φ x • F x := by
      apply integral_congr_ae
      filter_upwards [toLp_ae (ofReal φ hφ hc hs)] with x hx
      rw [hx]
      simp only [ofReal,RCLike.inner_apply,Complex.conj_ofReal,Complex.real_smul,mul_comm]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hs hh)),zero_smul])

/-- The annihilator of the actual compact positive test classes is trivial. -/
theorem orthogonal_range : (LinearMap.range toLp)ᗮ = ⊥ := by
  apply bot_unique
  intro F hF
  have hz : ∀ᵐ x ∂volume, x ∈ Ioi (0:ℝ) → F x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi (locallyIntegrableOn F)
    intro φ hφ hc hs
    rw [← inner_ofReal F φ hφ.continuous hc hs]
    exact (Submodule.mem_orthogonal _ _).mp hF _ (LinearMap.mem_range_self toLp _)
  have he : F = 0 := by
    apply Lp.ext
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hz,Lp.coeFn_zero (E := ℂ)
      (p := (2:ENNReal)) (μ := volume.restrict (Ioi (0:ℝ)))] with x hx h0
    exact hx.trans h0.symm
  exact he ▸ Submodule.zero_mem _

/-- Genuine compact continuous positive tests are dense in L²(Ioi0,dy). -/
theorem denseRange_toLp : DenseRange toLp := by
  have h : (LinearMap.range toLp).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_range
  change Dense (Set.range toLp)
  rw [dense_iff_closure_eq]
  have hh := congrArg (fun S : Submodule ℂ H => (S : Set H)) h
  simpa only [Submodule.topologicalClosure_coe,Submodule.top_coe,LinearMap.coe_range] using hh

end DirichletWeylBound.PositiveComplexL2Density
