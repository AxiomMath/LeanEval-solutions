module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCompactAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HalfWeightTargetMass
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaCompactAdjoint CuspCompactCore HyperbolicQuotient TernaryThetaCuspPairing

lemma fd_volume_lt_top : volume ModularGroup.fd<⊤ := by
  have hh : ModularGroup.fd⊆ModularGroup.fdo ∪ (ModularGroup.fd\ModularGroup.fdo) := by
    intro z hz
    by_cases ho : z∈ModularGroup.fdo
    · exact Or.inl ho
    · exact Or.inr ⟨hz,ho⟩
  calc volume ModularGroup.fd ≤ volume (ModularGroup.fdo ∪ (ModularGroup.fd\ModularGroup.fdo)) := measure_mono hh
       _ ≤ volume ModularGroup.fdo + volume (ModularGroup.fd\ModularGroup.fdo) := measure_union_le _ _
       _ = volume ModularGroup.fdo := by rw [boundary_null,add_zero]
       _ < ⊤ := volume_fdo_lt_top

def density (G : ℍ → ℂ) (τ : ℍ) : ℝ := weight τ*‖G τ‖^2

lemma continuous_density (G : ℍ → ℂ) (hG : Continuous G) : Continuous (density G) :=
  continuous_weight.mul (hG.norm.pow 2)

lemma density_nonneg (G : ℍ → ℂ) (τ : ℍ) : 0≤density G τ :=
  mul_nonneg (weight_pos τ).le (sq_nonneg _)

lemma density_bound (G : ℍ → ℂ) {C a : ℝ} (_hC : 0≤C) (ha : 0<a)
    (hb : ∀τ : ℍ, 1≤τ.im → ‖G τ‖≤C*Real.sqrt τ.im*Real.exp (-a*τ.im))
    (τ : ℍ) (hτ : 1≤τ.im) :
    density G τ≤C^2*((2:ℕ).factorial:ℝ)/(2*a)^2 := by
  have hex : Real.exp (-a*τ.im)^2=Real.exp (-(2*a)*τ.im) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hsq : ‖G τ‖^2≤C^2*τ.im*Real.exp (-(2*a)*τ.im) := by
    calc ‖G τ‖^2 ≤ (C*Real.sqrt τ.im*Real.exp (-a*τ.im))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hb τ hτ) 2
         _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt τ.im_pos.le,hex]
  have hs : Real.sqrt τ.im≤τ.im := Real.sqrt_le_self_iff.mpr (Or.inr hτ)
  calc density G τ = Real.sqrt τ.im*‖G τ‖^2 := rfl
       _ ≤ τ.im*‖G τ‖^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
       _ ≤ τ.im*(C^2*τ.im*Real.exp (-(2*a)*τ.im)) := mul_le_mul_of_nonneg_left hsq τ.im_pos.le
       _ = C^2*(τ.im^2*Real.exp (-(2*a)*τ.im)) := by ring
       _ ≤ C^2*(((2:ℕ).factorial:ℝ)/(2*a)^2) := mul_le_mul_of_nonneg_left
         (polynomial_exp_bound (by positivity : 0<2*a) 2 τ.im_pos.le) (sq_nonneg _)
       _ = _ := by ring

/-- Actual exponential target decay gives integrability of the half-weight mass on
the full modular domain, whose hyperbolic measure is finite. -/
lemma integrable_density (G : ℍ → ℂ) (hG : Continuous G) {C a : ℝ} (hC : 0≤C) (ha : 0<a)
    (hb : ∀τ : ℍ, 1≤τ.im → ‖G τ‖≤C*Real.sqrt τ.im*Real.exp (-a*τ.im)) :
    IntegrableOn (density G) ModularGroup.fd := by
  obtain ⟨B,hB⟩ := ((truncated_compact 1).image (continuous_density G hG)).bddAbove
  let M : ℝ := max B 0+C^2*((2:ℕ).factorial:ℝ)/(2*a)^2
  apply (integrableOn_const fd_volume_lt_top.ne (C:=M)).mono' (continuous_density G hG).aestronglyMeasurable
  filter_upwards [ae_restrict_mem ModularGroup.isClosed_fd.measurableSet] with τ hτ
  rw [Real.norm_of_nonneg (density_nonneg G τ)]
  by_cases hheight : τ.im≤1
  · exact (hB ⟨τ,⟨hτ,hheight⟩,rfl⟩).trans ((le_max_left B 0).trans (le_add_of_nonneg_right (by positivity)))
  · exact (density_bound G hC ha hb τ (le_of_not_ge hheight)).trans (le_add_of_nonneg_left (le_max_right B 0))

lemma integrable_bilinear (G H : ℍ → ℂ) (hG : Continuous G) (hH : Continuous H)
    (hGi : IntegrableOn (density G) ModularGroup.fd) (hHi : IntegrableOn (density H) ModularGroup.fd) :
    IntegrableOn (fun τ => (weight τ:ℂ)*G τ*star (H τ)) ModularGroup.fd := by
  apply (hGi.add hHi).mono' (((Complex.continuous_ofReal.comp continuous_weight).mul hG).mul hH.star).aestronglyMeasurable
  exact ae_of_all _ (fun τ => by
    change ‖(weight τ:ℂ)*G τ*star (H τ)‖≤density G τ+density H τ
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos τ).le,norm_star]
    have h : ‖G τ‖*‖H τ‖≤‖G τ‖^2+‖H τ‖^2 := by
      nlinarith [sq_nonneg (‖G τ‖-‖H τ‖),sq_nonneg ‖G τ‖,sq_nonneg ‖H τ‖]
    have hh := mul_le_mul_of_nonneg_left h (weight_pos τ).le
    simpa only [density,mul_add,mul_assoc] using hh)

end DirichletWeylBound.HalfWeightTargetMass
