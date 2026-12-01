module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspIntegralTransition
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspScalingTransition
open Matrix Matrix.SpecialLinearGroup KloostermanCosets CuspWidthArithmetic CuspStabilizer
open CongruenceSubgroup CuspNebentypus CuspScaling CuspEndDisjointness CuspTailEnergy
open Complex UpperHalfPlane OnePoint
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- The genuine width dilation multiplies complex coordinates by the exact positive width. -/
theorem dilation_coe (σ : SL2) (z : ℍ) :
    ((mapGL ℝ (dilation q σ) • z : ℍ) : ℂ) = (width q σ : ℂ) * (z:ℂ) := by
  rw [coe_smul_of_det_pos (by simp)]
  change ((Real.sqrt (width q σ : ℝ) : ℂ) * (z:ℂ) + (0:ℂ)) /
    ((0:ℂ) * (z:ℂ) + ((Real.sqrt (width q σ : ℝ))⁻¹ : ℝ)) = _
  simp only [add_zero,zero_mul,zero_add,ofReal_inv,div_inv_eq_mul]
  rw [mul_right_comm,← pow_two,← ofReal_pow,
    Real.sq_sqrt (show 0 ≤ (width q σ : ℝ) by positivity)]
  norm_cast

/-- Dilation converts an arbitrary integral translation into its exact fractional horizontal shift. -/
theorem dilation_translation (σ : SL2) (n : ℤ) (z : ℍ) :
    mapGL ℝ (translation n) • (mapGL ℝ (dilation q σ) • z) =
      mapGL ℝ (dilation q σ) • (((n:ℝ)/(width q σ:ℝ)) +ᵥ z) := by
  apply UpperHalfPlane.ext
  rw [translation_smul,UpperHalfPlane.coe_vadd,dilation_coe,dilation_coe,UpperHalfPlane.coe_vadd]
  have hw : (width q σ : ℂ) ≠ 0 := by exact_mod_cast (width_pos q σ).ne'
  push_cast
  field_simp

/-- Equivalent integral cusp scalings differ by one real horizontal translation and the actual Gamma0 action. -/
theorem exists_shift (τ σ : SL2) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp τ = cusp σ) :
    ∃ a : ℝ, ∀ z : ℍ, scaling q σ • z = mapGL ℝ g.val • (scaling q τ • (a +ᵥ z)) := by
  have hd : dilation q σ = dilation q τ := by
    apply Subtype.ext
    change !![_,0;0,_] = !![_,0;0,_]
    rw [CuspIntegralTransition.width_eq τ σ g hc]
  have he : σ = g.val * τ * (τ⁻¹ * g.val⁻¹ * σ) := by group
  obtain ⟨n,hn | hn⟩ := CuspIntegralTransition.triangular τ σ g hc
  all_goals
    refine ⟨(n:ℝ)/(width q τ:ℝ),fun z => ?_⟩
    simp only [scaling,hd,mul_smul]
    rw [he,hn,map_mul,map_mul,mul_smul,mul_smul]
    apply congrArg (fun w : ℍ => mapGL ℝ g.val • w)
    apply congrArg (fun w : ℍ => mapGL ℝ τ • w)
  · exact dilation_translation τ n z
  · change (-translation n • (mapGL ℝ (dilation q τ) • z)) = _
    rw [ModularGroup.SL_neg_smul]
    exact dilation_translation τ n z

/-- Literal positive-height slices in equivalent cusp charts differ by a fixed scalar and real shift. -/
theorem exists_slice_shift (χ : DirichletCharacter ℂ q) {F : ℍ → ℂ}
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (τ σ : SL2) (g : Gamma0 q) (hc : mapGL ℝ g.val • cusp τ = cusp σ) :
    ∃ a : ℝ, ∀ y : ℝ, 0 < y → ∀ x : ℝ,
      slice (q := q) F σ y x = nebentypus χ g * slice (q := q) F τ y (x+a) := by
  obtain ⟨a,ha⟩ := exists_shift τ σ g hc
  refine ⟨a,fun y hy x => ?_⟩
  unfold slice
  rw [ha]
  change F (g • (scaling q τ • (a +ᵥ ofComplex (⟨x,y⟩:ℂ)))) = _
  rw [hF]
  apply congrArg (fun w : ℍ => nebentypus χ g * F (scaling q τ • w))
  apply UpperHalfPlane.ext
  simp only [UpperHalfPlane.coe_vadd,UpperHalfPlane.ofComplex_apply_of_im_pos
    (z := (⟨x,y⟩:ℂ)) hy,UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x+a,y⟩:ℂ)) hy]
  apply Complex.ext <;> simp [add_comm]

end DirichletWeylBound.CuspScalingTransition
