module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaIsotropicStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOrbitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaIsotropicStrip
open UpperHalfPlane Complex MeasureTheory Set Matrix Matrix.SpecialLinearGroup
open TernaryTraceZero TernaryThetaInvariant TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaFiberPeriods
open TernaryThetaOrbitPeriods TernaryThetaDomainPairing TernaryThetaCuspPairing
open scoped MatrixGroups Pointwise

variable (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (w : Fiber N r n)
  (σ : SL(2,ℤ)) (t : ℝ) (ht : t≠0)
  (hw : point N r w=conjugate (realMatrix σ) ![0,t,0])
  (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
  (hI : ∀ (g : group N) (z : ℍ), F (g • z)=F z)

include hI in
lemma pairing_invariant (v : ℝ) (hv : 0<v)
    (k : MulAction.stabilizer (group N) w) (z : ℍ) :
    star (F (k • z))*gaussian N r v w (k • z) = star (F z)*gaussian N r v w z := by
  change star (F (k.val • z))*gaussian N r v w (k.val • z) = _
  rw [hI]
  congr 1
  have he := gaussian_action N r n k.val w z v hv
  rw [MulAction.mem_stabilizer_iff.mp k.property] at he
  exact he

include ht hw hF hd hI in
/-- Genuine integrability on the full-height cusp strip follows from the actual
noncompact principal-domain orbit unfolding, not from a formal integral identity. -/
lemma integrableOn_strip (v : ℝ) (hv : 0<v) :
    IntegrableOn (fun z => star (F z)*gaussian N r v w z)
      (σ • HorocycleFundamentalDomain.strip (N:ℝ)) := by
  apply ((RelativePrincipalDomain.fundamental (group N) (MulAction.stabilizer (group N) w)).integrableOn_iff
    (TernaryThetaIsotropicStabilizer.fundamental N r n w σ t ht hw)
    (pairing_invariant N r n w F hI v hv)).mp
  exact (orbit_period N r n F hF hd hI w v hv).1

include ht hw hI in
lemma orbitPeriod_eq_strip (v : ℝ) (hv : 0<v) :
    orbitPeriod N r n F v w =
      ∫ z in σ • HorocycleFundamentalDomain.strip (N:ℝ), star (F z)*gaussian N r v w z := by
  exact (RelativePrincipalDomain.fundamental (group N) (MulAction.stabilizer (group N) w)).setIntegral_eq
    (TernaryThetaIsotropicStabilizer.fundamental N r n w σ t ht hw)
    (pairing_invariant N r n w F hI v hv)

omit [NeZero N] in
include hw in
lemma gaussian_coordinates (v : ℝ) (z : ℍ) :
    gaussian N r v w (σ • z) = (Real.exp (-(2*Real.pi*v)*(t^2/(2*z.im^2))):ℂ) := by
  rw [gaussian,hw,←realMatrix_smul,TernaryThetaMajorant.invariant,
    TernaryThetaCoordinates.majorant_coordinates]
  simp

include ht hw hF hd hI in
lemma integrableOn_coordinates (v : ℝ) (hv : 0<v) :
    IntegrableOn (fun z => star (F (σ • z))*(Real.exp (-(2*Real.pi*v)*(t^2/(2*z.im^2))):ℂ))
      (HorocycleFundamentalDomain.strip (N:ℝ)) := by
  have hi := ((measurePreserving_smul (mapGL ℝ σ) volume).integrableOn_image
    (measurableEmbedding_const_smul _)).mp (integrableOn_strip N r n w σ t ht hw F hF hd hI v hv)
  change IntegrableOn (fun z => star (F (σ • z))*gaussian N r v w (σ • z)) _ at hi
  simpa only [gaussian_coordinates N r n w σ t hw] using hi

include ht hw hI in
/-- Exact nilpotent-orbit period in ordinary cusp coordinates, with no height cutoff. -/
lemma orbitPeriod_coordinates (v : ℝ) (hv : 0<v) :
    orbitPeriod N r n F v w =
      ∫ z in HorocycleFundamentalDomain.strip (N:ℝ),
        star (F (σ • z))*(Real.exp (-(2*Real.pi*v)*(t^2/(2*z.im^2))):ℂ) := by
  rw [orbitPeriod_eq_strip N r n w σ t ht hw F hI v hv]
  have he : (∫ z in σ • HorocycleFundamentalDomain.strip (N:ℝ), star (F z)*gaussian N r v w z) =
      ∫ z in HorocycleFundamentalDomain.strip (N:ℝ), star (F (σ • z))*gaussian N r v w (σ • z) :=
    (measurePreserving_smul (mapGL ℝ σ) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) _ _
  rw [he]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => congrArg (fun a => star (F (σ • z))*a)
    (gaussian_coordinates N r n w σ t hw v z))

end DirichletWeylBound.TernaryThetaIsotropicStrip
