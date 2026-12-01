module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveTwoRealScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareBesselScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonSeedMinusKernelScaling
open Complex MeasureTheory Set
open scoped ComplexConjugate

lemma ratio_scale {n m C y : ℝ} (hn : 0<n) (hm : 0<m) (hC : 0<C) (hy : 0<y)
    (v w : ℝ) :
    (Real.sqrt (n*m)/C)^2*(n*w)/((n*v)^2+(n*y)^2)=m*w/(C^2*(v^2+y^2)) := by
  have hd : v^2+y^2≠0 := ne_of_gt (by nlinarith [sq_nonneg v])
  rw [div_pow,Real.sq_sqrt (mul_nonneg hn.le hm.le)]
  rw [show (n*v)^2+(n*y)^2=n^2*(v^2+y^2) by ring]
  field_simp

/-- The exact phase and second-seed argument after simultaneous coordinate scaling. -/
lemma phase_scale {n m C y : ℝ} (hn : 0<n) (hm : 0<m) (hC : 0<C) (hy : 0<y) (v : ℝ) :
    -(n*v)+(Real.sqrt (n*m)/C)^2*(n*v)/((n*v)^2+(n*y)^2)=
      -n*v+m*v/(C^2*(v^2+y^2)) := by
  rw [ratio_scale hn hm hC hy]
  ring

/-- Pointwise scaling of the original Gram integrand, with all normalization constants. -/
theorem integrand_scale (n m : ℕ) (hn : 0<n) (hm : 0<m) (φ ψ : ℝ→ℂ)
    {C y : ℝ} (hC : 0<C) (hy : 0<y) (v : ℝ) :
    PoincareGram.gramKernel (n:ℤ) (-(m:ℤ)) (PoincareBesselScaling.seed n φ)
      (PoincareBesselScaling.seed m ψ) C y v =
      (n:ℂ)^2*(Real.sqrt ((n:ℝ)*m):ℂ)⁻¹*
        CommonSeedMinusKernel.integrand φ ψ (Real.sqrt ((n:ℝ)*m)/C) ((n:ℝ)*y) ((n:ℝ)*v) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hy0 : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
  have hs : (Real.sqrt ((n:ℝ)*m):ℂ)=(Real.sqrt n:ℂ)*(Real.sqrt m:ℂ) := by
    rw [Real.sqrt_mul hnR.le,ofReal_mul]
  unfold PoincareGram.gramKernel PoincareBesselScaling.seed PoincareFourier.kernel
    CommonSeedMinusKernel.integrand PoincareFourier.phase
  simp only [Int.cast_natCast,Int.cast_neg,neg_mul]
  rw [phase_scale hnR hmR hC hy,ratio_scale hnR hmR hC hy]
  simp only [mul_div_assoc,map_mul,map_inv₀,conj_ofReal,ofReal_mul,ofReal_natCast,hs,mul_inv]
  field_simp
  ring

/-- The actual opposite-sign n,-m Gram integral, with exact positive-seed scaling. -/
theorem integral_scale (n m : ℕ) (hn : 0<n) (hm : 0<m) (φ ψ : ℝ→ℂ) {C : ℝ} (hC : 0<C) :
    (∫y in Ioi (0:ℝ),∫v : ℝ,PoincareGram.gramKernel (n:ℤ) (-(m:ℤ))
      (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) C y v)=
      (Real.sqrt ((n:ℝ)*m):ℂ)⁻¹*
        CommonSeedMinusKernel.value φ ψ (Real.sqrt ((n:ℝ)*m)/C) := by
  calc
    _ = ∫y in Ioi (0:ℝ),∫v : ℝ,(n:ℂ)^2*(Real.sqrt ((n:ℝ)*m):ℂ)⁻¹*
        CommonSeedMinusKernel.integrand φ ψ (Real.sqrt ((n:ℝ)*m)/C) ((n:ℝ)*y) ((n:ℝ)*v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      apply integral_congr_ae
      filter_upwards [] with v
      exact integrand_scale n m hn hm φ ψ hC hy v
    _ = _ := by
      exact PositiveTwoRealScaling.integral_scale_normalized _ (by exact_mod_cast hn) _

end DirichletWeylBound.CommonSeedMinusKernelScaling
