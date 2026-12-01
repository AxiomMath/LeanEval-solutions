module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusKernelScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusBesselTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonSeedMinusBesselConsumer
open Complex MeasureTheory Set OriginalCompactKLSpectralProduct PositiveWeightedL2Core
open scoped ComplexConjugate

/-- The actual original-transform K integrand, with exact full-real normalization. -/
def integrand (φ ψ : ℝ→ℂ) (X t : ℝ) : ℂ :=
  (t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*(Real.cosh (Real.pi*t):ℂ)*
    BesselK.K (I*(2*t:ℝ)) (4*Real.pi*X)*OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
      conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)
lemma integrand_eq (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (X t : ℝ) :
    integrand φ ψ X t=CompactKIntegral.kernel (spatialCore φ hφ ha hφs)
      (spatialCore ψ hψ hc hψs) (4*Real.pi*X) t := by
  simp only [integrand,transform_eq φ hφ ha hφs,transform_eq ψ hψ hc hψs,CompactKIntegral.kernel]
  ring
/-- Both absolute convergence and the pointwise literal opposite-sign kernel identity. -/
theorem convergent_identity (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d X : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hX : 0<X) :
    Integrable (integrand φ ψ X) ∧ CommonSeedMinusKernel.value φ ψ X=
      (4*(X:ℂ)/(Real.pi:ℂ)^2)*∫t : ℝ,integrand φ ψ X t := by
  constructor
  · apply (CompactKIntegral.integrable_kernel (spatialCore φ hφ ha hφs)
      (spatialCore ψ hψ hc hψs) (x:=4*Real.pi*X) (by positivity)).congr
    exact Filter.Eventually.of_forall (fun t => (integrand_eq φ ψ hφ hψ ha hc hφs hψs X t).symm)
  · rw [CommonSeedMinusBesselIdentity.value φ ψ hφ hψ ha hc hφs hψs hX]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by unfold integrand;ring)

/-- Actual n,-m Poincare Gram consumer with exact 4/(pi² C), preserving seed and conjugation. -/
theorem poincare (n m : ℕ) (hn : 0<n) (hm : 0<m) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c d C : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hC : 0<C) :
    (∫y in Ioi (0:ℝ),∫v : ℝ,PoincareGram.gramKernel (n:ℤ) (-(m:ℤ))
      (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) C y v)=
      (4/((Real.pi:ℂ)^2*(C:ℂ)))*∫t : ℝ,integrand φ ψ (Real.sqrt ((n:ℝ)*m)/C) t := by
  have hs : 0<Real.sqrt ((n:ℝ)*m) := Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))
  rw [CommonSeedMinusKernelScaling.integral_scale n m hn hm φ ψ hC,
    (convergent_identity φ ψ hφ hψ ha hc hφs hψs (div_pos hs hC)).2]
  have hsc := Complex.ofReal_ne_zero.mpr hs.ne'
  have hCc := Complex.ofReal_ne_zero.mpr hC.ne'
  rw [Complex.ofReal_div]
  field_simp

/-- Exact half-line conversion to the already defined minus transform. -/
theorem minus_transform (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d X : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hX : 0<X) :
    CommonSeedMinusKernel.value φ ψ X=(2*(X:ℂ)/(Real.pi:ℂ))*
      MinusBesselTransform.transform (fun t : ℝ => (Real.cosh (Real.pi*t):ℂ)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
          conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)) (4*Real.pi*X) := by
  have hi := (convergent_identity φ ψ hφ hψ ha hc hφs hψs hX).1
  have he (t : ℝ) : integrand φ ψ X (-t)=integrand φ ψ X t := by
    simp only [integrand_eq φ ψ hφ hψ ha hc hφs hψs,CompactKIntegral.kernel,
      Complex.ofReal_neg,mul_neg,Real.sinh_neg,Real.cosh_neg,BesselK.K_neg_order,
      CompactKLSpectralProduct.forward_even]
    ring
  have hn := integral_comp_neg_Ioi 0 (integrand φ ψ X)
  simp only [neg_zero,he] at hn
  have hh := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn] at hh
  rw [(convergent_identity φ ψ hφ hψ ha hc hφs hψs hX).2,←hh,MinusBesselTransform.transform]
  have hk (t : ℝ) : MinusBesselTransform.integrand (fun t : ℝ => (Real.cosh (Real.pi*t):ℂ)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
          conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)) (4*Real.pi*X) t=integrand φ ψ X t := by
    unfold MinusBesselTransform.integrand integrand
    ring
  simp_rw [hk]
  push_cast
  ring

end DirichletWeylBound.CommonSeedMinusBesselConsumer
