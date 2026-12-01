module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalCoreMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactCoreL2Control
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalCoreEstimate
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspCompactCore
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- The original quotient norm is bounded by actual compact real/imaginary restrictions
plus the true all-cusp tail, with the exact original hyperbolic density retained. -/
theorem mass_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q) {Y C : ℝ}
    (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hden : ∀ z ∈ coreCover q Y, 1 / z.im ^ 2 ≤ C)
    (a b : Lp ℝ 2 (volume : Measure ℂ))
    (ha : ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' coreCover q Y),
      a w = (representative χ f (UpperHalfPlane.ofComplex w)).re)
    (hb : ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' coreCover q Y),
      b w = (representative χ f (UpperHalfPlane.ofComplex w)).im) :
    ENNReal.ofReal (‖f‖ ^ 2) ≤ ENNReal.ofReal (C * (‖a‖ ^ 2 + ‖b‖ ^ 2)) +
      CuspChartMass.quotientTail f Y := by
  have hm := (measurable_representative χ f).norm.pow_const 2 |>.ennreal_ofReal
  have hi : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z : UpperHalfPlane,
      ENNReal.ofReal (‖representative χ f (g • z)‖ ^ 2) =
      ENNReal.ofReal (‖representative χ f z‖ ^ 2) := by
    intro g z
    rw [representative_automorphic,norm_mul,EffectiveNebentypus.norm_character,one_mul]
  have h := CuspidalCoreMass.quotient_le_core_add_tail hY _ hm hi
  have he : (∫⁻ z in HyperbolicQuotient.gamma0Domain q,
      ENNReal.ofReal (‖representative χ f z‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← L2MassControl.lintegral_sq_norm f]
    apply lintegral_congr_ae
    filter_upwards [representative_ae_domain χ f] with z hz
    rw [hz]
  have ht : (∫⁻ z in HyperbolicQuotient.gamma0Domain q ∩ ends (q := q) Y,
      ENNReal.ofReal (‖representative χ f z‖ ^ 2)) = CuspChartMass.quotientTail f Y :=
    CuspChartMass.actualTail_congr (representative_ae_domain χ f) Y
  rw [he,ht] at h
  exact h.trans (add_le_add (CompactCoreL2Control.mass_le_real_imag (coreCover_compact Y)
    _ (measurable_representative χ f) hC hden a b ha hb) le_rfl)

end DirichletWeylBound.CuspidalCoreEstimate
