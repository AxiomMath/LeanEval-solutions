module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveTestSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Covering.Besicovitch
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSecondInverse
import LeanEval.DirichletWeyl.WeylBoundDraft.TwoMomentFactor

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffineWeakKernel
open Set MeasureTheory CompactPositiveTest PositiveTestSpace

/-- The constant and first moments of the same genuine compact test space. -/
@[expose] def moments : space →ₗ[ℝ] (ℝ × ℝ) where
  toFun φ := (∫ x, x * φ.1 x, ∫ x, φ.1 x)
  map_add' φ ψ := by
    apply Prod.ext
    · change (∫ x, x * (φ.1 x + ψ.1 x)) = _
      simp_rw [mul_add]
      exact integral_add
        ((continuous_id.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.1.mul_left)
        ((continuous_id.mul ψ.2.1.continuous).integrable_of_hasCompactSupport ψ.2.2.1.mul_left)
    · exact integral_add (φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2.1)
        (ψ.2.1.continuous.integrable_of_hasCompactSupport ψ.2.2.1)
  map_smul' c φ := by
    apply Prod.ext
    · change (∫ x, x * (c * φ.1 x)) = c * ∫ x, x * φ.1 x
      simp_rw [show ∀ x : ℝ, x * (c * φ.1 x) = c * (x * φ.1 x) from fun x => by ring]
      exact integral_const_mul c _
    · exact integral_smul c _

theorem affine_pair (A B : ℂ) (φ : space) :
    (∫ x, φ.1 x • (x • A + B)) = (moments φ).1 • A + (moments φ).2 • B := by
  have hi1 : Integrable (fun x => (x * φ.1 x) • A) :=
    ((continuous_id.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.1.mul_left).smul_const A
  have hi2 : Integrable (fun x => φ.1 x • B) :=
    (φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2.1).smul_const B
  simp_rw [smul_add, smul_smul, mul_comm (φ.1 _) (_ : ℝ)]
  rw [integral_add hi1 hi2, integral_smul_const, integral_smul_const]
  rfl

/-- A complex distribution with vanishing second derivative is globally affine on positive heights. -/
theorem classify {m : ℝ → ℂ} (hm : LocallyIntegrableOn m (Ioi 0))
    (hw : ∀ φ : ℝ → ℝ, Good φ → ∫ x, deriv (deriv φ) x • m x = 0) :
    ∃ A B : ℂ, m =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x => x • A + B) := by
  have hk : moments.ker ≤ (pairing m hm).ker := by
    intro φ hφ
    have hz : moments φ = 0 := hφ
    have h1 : ∫ x, x * φ.1 x = 0 := congrArg Prod.fst hz
    have h0 : ∫ x, φ.1 x = 0 := congrArg Prod.snd hz
    obtain ⟨η,hη,he⟩ := CompactSecondInverse.exists_inverse φ.2 h0 h1
    change (∫ x, φ.1 x • m x) = 0
    simpa only [he] using hw η hη
  obtain ⟨A,B,hAB⟩ := TwoMomentFactor.factor moments (pairing m hm) hk
  refine ⟨A,B,?_⟩
  have hc : Continuous (fun x : ℝ => x • A + B) := (continuous_id.smul continuous_const).add continuous_const
  have hloc := (hc.locallyIntegrable (μ := volume)).locallyIntegrableOn (s := Ioi (0:ℝ))
  have hz : ∀ᵐ x ∂volume, x ∈ Ioi (0:ℝ) → (m x - (x • A + B)) = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi (hm.sub hloc)
    intro φ hφ hcs hs
    let ψ : space := ⟨φ,⟨hφ,hcs,hs⟩⟩
    have h := (hAB ψ).trans (affine_pair A B ψ).symm
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_pair hm ψ.2) (integrable_pair hloc ψ.2)]
    exact sub_eq_zero.mpr h
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hz] with x hx
  exact sub_eq_zero.mp hx

end DirichletWeylBound.AffineWeakKernel
