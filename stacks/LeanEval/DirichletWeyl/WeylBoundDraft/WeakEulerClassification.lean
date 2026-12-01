module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveTestSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Covering.Besicovitch
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactEulerInverse
import LeanEval.DirichletWeyl.WeylBoundDraft.TwoMomentFactor

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.WeakEulerClassification
open Set MeasureTheory CompactPositiveTest PositiveTestSpace
open scoped ContDiff

/-- The exact two classical Euler solutions, with arbitrary complex coefficients. -/
@[expose] def model (A B : ℂ) (y : ℝ) : ℂ := y^3 • A + (1/y^2) • B

theorem model_local (A B : ℂ) : LocallyIntegrableOn (model A B) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  exact ((continuousOn_id.pow 3).smul continuousOn_const).add
    ((continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt hx))).smul continuousOn_const)

/-- Exact pairing of the Euler model with any actual compact positive test. -/
theorem model_pair (A B : ℂ) (φ : space) :
    (∫ x, φ.1 x • model A B x) =
      (moments φ).1 • A + (moments φ).2 • B := by
  have hi1 : Integrable (fun x => (x^3 * φ.1 x) • A) :=
    ((pow_mul_good φ.2 3).1.continuous.integrable_of_hasCompactSupport
      (pow_mul_good φ.2 3).2.1).smul_const A
  have hi2 : Integrable (fun x => (φ.1 x / x^2) • B) :=
    ((div_pow_good φ.2 2).1.continuous.integrable_of_hasCompactSupport
      (div_pow_good φ.2 2).2.1).smul_const B
  have he (x : ℝ) : φ.1 x • model A B x =
      (x^3 * φ.1 x) • A + (φ.1 x / x^2) • B := by
    simp only [model, smul_add, smul_smul]
    congr 2 <;> ring
  simp_rw [he]
  rw [integral_add hi1 hi2, integral_smul_const, integral_smul_const]
  rfl

/-- Global weak Euler classification without any a priori smoothness or regularity premise. -/
theorem classify {m : ℝ → ℂ} (hm : LocallyIntegrableOn m (Ioi 0))
    (hw : ∀ η : ℝ → ℝ, Good η →
      (∫ x in Ioi (0:ℝ), (deriv (deriv η) x - 6 * η x / x^2) • m x) = 0) :
    ∃ A B : ℂ, m =ᵐ[volume.restrict (Ioi (0:ℝ))] model A B := by
  have hk : moments.ker ≤ (pairing m hm).ker := by
    intro φ hφ
    have hz : moments φ = 0 := hφ
    have hp : ∫ x, x^3*φ.1 x = 0 := congrArg Prod.fst hz
    have hn : ∫ x, φ.1 x / x^2 = 0 := congrArg Prod.snd hz
    obtain ⟨η,hη,he⟩ := CompactEulerInverse.exists_inverse φ.2 hn hp
    change (∫ x, φ.1 x • m x) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.2.2.2 h)), zero_smul])]
    rw [← hw η hη]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [he x hx]
  obtain ⟨A,B,hAB⟩ := TwoMomentFactor.factor moments (pairing m hm) hk
  refine ⟨A,B, ?_⟩
  have hz : ∀ᵐ x ∂volume, x ∈ Ioi (0:ℝ) → (m - model A B) x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi
      (hm.sub (model_local A B))
    intro φ hφ hc hp
    let ψ : space := ⟨φ,⟨hφ,hc,hp⟩⟩
    have ht : (∫ x, φ x • m x) = ∫ x, φ x • model A B x :=
      (hAB ψ).trans (model_pair A B ψ).symm
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_pair hm ψ.2) (integrable_pair (model_local A B) ψ.2), ht, sub_self]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hz] with x hx
  exact sub_eq_zero.mp hx

end DirichletWeylBound.WeakEulerClassification
