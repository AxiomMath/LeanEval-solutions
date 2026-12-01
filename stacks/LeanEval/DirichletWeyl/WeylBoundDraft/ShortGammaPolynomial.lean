module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WideBesselScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortGammaPolynomial
open Complex Set

/-- Two shifts of length at most one give a uniform polynomial comparison on the entire strip. -/
theorem exists_relative_bound : ∃C : ℝ,0<C ∧ ∀a u : ℝ,a∈Icc (1/2:ℝ) (5/2) →
    ‖Gamma ((a:ℂ)+I*(u:ℂ))‖≤C*(1+|u|)^2*‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖ ∧
    ‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖≤C*‖Gamma ((a:ℂ)+I*(u:ℂ))‖ := by
  obtain ⟨A,hA,hp⟩ := GL2InteriorGamma.exists_Gamma_positive_shift (1/2) (5/2) (by norm_num)
  obtain ⟨B,hB,hm⟩ := GL2InteriorGamma.exists_Gamma_negative_shift (1/2) (5/2) (by norm_num)
  refine ⟨A^2+B^2,by positivity,?_⟩
  intro a u ha
  let d := (a-1/2)/2
  have hd : 0≤d := by dsimp [d];linarith [ha.1]
  have hd1 : d≤1 := by dsimp [d];linarith [ha.2]
  have hmid : 1/2+d≤5/2 := by linarith
  have he : 1/2+d+d=a := by dsimp [d];ring
  have hpow : (1+|u|)^d≤1+|u| := by
    have h := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg u)) hd1
    simpa only [Real.rpow_one] using h
  have hneg : (1+|u|)^(-d)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg u)) (by linarith)
  have hp1 := hp (1/2) d u le_rfl (by norm_num) hd hd1
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hp1
  have hp2 := hp (1/2+d) d u (by linarith) hmid hd hd1
  rw [he] at hp2
  have hm1 := hm (1/2+d) d u (by linarith) hmid hd hd1
  have hm2 := hm a d u (by dsimp [d];linarith [ha.1]) ha.2 hd hd1
  have hm1' : ‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖≤B*‖Gamma (((1/2+d:ℝ):ℂ)+I*(u:ℂ))‖ := by
    norm_num only [add_sub_cancel_right,Complex.ofReal_div,Complex.ofReal_ofNat] at hm1
    apply hm1.trans
    calc
      _ ≤ B*1*‖Gamma (((1/2+d:ℝ):ℂ)+I*(u:ℂ))‖ := by gcongr
      _ = _ := by ring
  have hm2' : ‖Gamma (((1/2+d:ℝ):ℂ)+I*(u:ℂ))‖≤B*‖Gamma ((a:ℂ)+I*(u:ℂ))‖ := by
    rw [show a-d=1/2+d by dsimp [d];ring] at hm2
    apply hm2.trans
    calc
      _ ≤ B*1*‖Gamma ((a:ℂ)+I*(u:ℂ))‖ := by gcongr
      _ = _ := by ring
  constructor
  · calc
      _ ≤ A*(1+|u|)^d*(A*(1+|u|)^d*‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖) :=
        hp2.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      _ ≤ A*(1+|u|)*(A*(1+|u|)*‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖) := by gcongr
      _ = A^2*(1+|u|)^2*‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖ := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg A,sq_nonneg B]
  · calc
      _ ≤ B*(B*‖Gamma ((a:ℂ)+I*(u:ℂ))‖) := hm1'.trans (mul_le_mul_of_nonneg_left hm2' hB.le)
      _ = B^2*‖Gamma ((a:ℂ)+I*(u:ℂ))‖ := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg A,sq_nonneg B]

/-- Exact half-line Gamma norm supplies the exponential factor that will cancel. -/
theorem exists_inverse_bound : ∃C : ℝ,0<C ∧ ∀a u : ℝ,a∈Icc (1/2:ℝ) (5/2) →
    ‖Gamma ((a:ℂ)+I*(u:ℂ))‖⁻¹≤C*Real.sqrt (Real.cosh (Real.pi*u)) := by
  obtain ⟨C,hC,hb⟩ := exists_relative_bound
  refine ⟨C/Real.sqrt Real.pi,by positivity,?_⟩
  intro a u ha
  have h := (hb a u ha).2
  have hGa : 0<‖Gamma ((a:ℂ)+I*(u:ℂ))‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by simp;linarith [ha.1]))
  have hGh : 0<‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by norm_num))
  calc
    _ ≤ C/‖Gamma ((1/2:ℂ)+I*(u:ℂ))‖ := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hGa hGh).mpr (by simpa using h)
    _ = _ := by rw [BesselJ.norm_Gamma_half_imaginary];field_simp

/-- A polynomial divided by cosh, uniformly even through the canceled half-order point. -/
theorem exists_canceled_bound : ∃C : ℝ,0<C ∧ ∀c u : ℝ,c∈Icc (0:ℝ) (3/4) →
    ‖LowPlusBessel.canceledRatio ((c:ℂ)+(u:ℂ)*I)‖≤C*(1+|u|)^4/Real.cosh (Real.pi*u) := by
  obtain ⟨C,hC,hb⟩ := exists_relative_bound
  refine ⟨C^2,by positivity,?_⟩
  intro c u hc
  have hp := (hb (3/2+c) u (by constructor <;> linarith [hc.1,hc.2])).1
  have hm := (hb (3/2-c) (-u) (by constructor <;> linarith [hc.1,hc.2])).1
  simp only [abs_neg] at hm
  rw [BesselJ.norm_Gamma_half_imaginary] at hp hm
  simp only [mul_neg,Real.cosh_neg] at hm
  rw [LowPlusBessel.canceledRatio,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have he1 : (3/2:ℂ)+((c:ℂ)+(u:ℂ)*I)=((3/2+c:ℝ):ℂ)+I*(u:ℂ) := by push_cast;ring
  have he2 : (3/2:ℂ)-((c:ℂ)+(u:ℂ)*I)=((3/2-c:ℝ):ℂ)+I*((-u:ℝ):ℂ) := by push_cast;ring
  rw [he1,he2]
  calc
    _ ≤ (C*(1+|u|)^2*(Real.sqrt Real.pi/Real.sqrt (Real.cosh (Real.pi*u))))^2/Real.pi := by
      rw [pow_two]
      gcongr
    _ = _ := by
      rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (Real.cosh_pos _).le]
      field_simp

end DirichletWeylBound.ShortGammaPolynomial
