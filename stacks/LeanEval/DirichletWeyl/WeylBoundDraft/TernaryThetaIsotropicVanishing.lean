module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaIsotropicStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorocycleIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaIsotropicVanishing
open UpperHalfPlane Complex Matrix MeasureTheory Set
open TernaryTraceZero TernaryThetaInvariant TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaFiberPeriods
open TernaryThetaOrbitPeriods TernaryThetaDomainPairing TernaryThetaCuspPairing TernaryThetaKernelCoefficient
open TernaryThetaIsotropicStrip PoincareUnfolding
open scoped MatrixGroups Pointwise

lemma orbitPeriod_zero (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (w : Fiber N r n)
    (σ : SL(2,ℤ)) (t : ℝ) (ht : t≠0)
    (hw : point N r w=conjugate (realMatrix σ) ![0,t,0])
    (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (hI : ∀ (g : group N) (z : ℍ), F (g • z)=F z)
    (hmean : ∀ (y : ℝ) (hy : 0<y), (∫x in Ico (0:ℝ) (N:ℝ), F (σ • horizontal y hy x))=0)
    (v : ℝ) (hv : 0<v) : orbitPeriod N r n F v w=0 := by
  rw [orbitPeriod_coordinates N r n w σ t ht hw F hI v hv]
  rw [HorocycleIntegral.integral_coordinates (N:ℝ) _
    (integrableOn_coordinates N r n w σ t ht hw F hF hd hI v hv)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0<y at hy
  have he (x : ℝ) :
      complexLift (fun z => star (F (σ • z))*(Real.exp (-(2*Real.pi*v)*(t^2/(2*z.im^2))):ℂ)) (⟨x,y⟩:ℂ) =
      (((1/y)^2:ℝ):ℂ)*(star (F (σ • horizontal y hy x))*(Real.exp (-(2*Real.pi*v)*(t^2/(2*y^2))):ℂ)) := by
    simp only [complexLift,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy,
      horizontal,UpperHalfPlane.im,Complex.real_smul]
  simp_rw [he]
  simp only [Complex.star_def]
  rw [integral_const_mul,integral_mul_const,integral_conj,hmean,map_zero,zero_mul,mul_zero]
  rfl

end DirichletWeylBound.TernaryThetaIsotropicVanishing
