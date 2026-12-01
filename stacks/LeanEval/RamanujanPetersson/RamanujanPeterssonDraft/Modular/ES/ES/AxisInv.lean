module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.AxisInt

set_option maxSynthPendingDepth 3

/-!
# The substitution `s ↦ 1/s` on the half-line
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open MeasureTheory Set

theorem inv_image_Ioi (a : ℝ) (ha : 0 < a) : (fun u : ℝ => u⁻¹) '' Ioi a = Ioo 0 a⁻¹ := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : a < u := hu
    have : 0 < u := lt_trans ha hu'
    exact ⟨inv_pos.mpr this, (inv_lt_inv₀ this ha).mpr hu'⟩
  · rintro ⟨h0, h1⟩
    refine ⟨x⁻¹, ?_, inv_inv x⟩
    show a < x⁻¹
    rw [lt_inv_comm₀ ha h0]; exact h1

theorem hasDerivWithin_inv (a : ℝ) (ha : 0 < a) :
    ∀ u ∈ Ioi a, HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi a) u := by
  intro u hu
  have : u ≠ 0 := (lt_trans ha hu).ne'
  exact (hasDerivAt_inv this).hasDerivWithinAt

theorem injOn_inv (a : ℝ) : InjOn (fun u : ℝ => u⁻¹) (Ioi a) := fun x _ y _ h => inv_injective h

/-- Substitution `s = 1/u`: integrability. -/
theorem integrableOn_inv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (ha : 0 < a)
    (h : ℝ → E) :
    IntegrableOn h (Ioo 0 a⁻¹) ↔ IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹ • h u⁻¹) (Ioi a) := by
  rw [← inv_image_Ioi a ha,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun u : ℝ => u⁻¹)
      (f' := fun u => -(u ^ 2)⁻¹) measurableSet_Ioi (hasDerivWithin_inv a ha) (injOn_inv a) h]
  refine integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]

/-- Substitution `s = 1/u`: integral. -/
theorem integral_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (ha : 0 < a)
    (h : ℝ → E) :
    ∫ s in Ioo 0 a⁻¹, h s = ∫ u in Ioi a, (u ^ 2)⁻¹ • h u⁻¹ := by
  rw [← inv_image_Ioi a ha,
    integral_image_eq_integral_abs_deriv_smul (f := fun u : ℝ => u⁻¹)
      (f' := fun u => -(u ^ 2)⁻¹) measurableSet_Ioi (hasDerivWithin_inv a ha) (injOn_inv a) h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]

end RamanujanPetersson
