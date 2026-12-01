module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddOrbitPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddSupport
public import Mathlib.Algebra.Group.Int.Units

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedSplitGeometry
open UpperHalfPlane Matrix MeasureTheory Set CongruenceSubgroup
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryTraceZero
open TernaryThetaRamifiedOddCoefficient TernaryThetaRamifiedOddOrbitPeriods
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- The literal split norm-one vector diag(1,-1) in the original level-q² lattice. -/
def diagonal : Fiber (q*q) 0 1 := ⟨![1,0,0],by
  rw [TernaryThetaZeroCoefficient.index_zero_coset]
  norm_num <;> right <;> rfl⟩

lemma point_diagonal : TernaryThetaCosetKernel.point (q*q) 0 (diagonal (q:=q))=![1,0,0] := by
  rw [TernaryThetaCosetRegularity.point_zero]
  ext i
  fin_cases i <;> norm_num [diagonal,TernaryGaussianLattice.real,TernaryThetaLattice.parameter] <;> right <;> rfl

lemma negative_diagonal (z : ℍ) :
    TernaryThetaOddSchwartz.negative z (TernaryThetaCosetKernel.point (q*q) 0 (diagonal (q:=q)))=
      2*z.re/z.im := by
  rw [point_diagonal,TernaryThetaOddSchwartz.negative_formula]
  simp

lemma majorant_diagonal (z : ℍ) :
    TernaryThetaMajorant.majorant z (TernaryThetaCosetKernel.point (q*q) 0 (diagonal (q:=q)))=
      1+2*(z.re/z.im)^2 := by
  rw [point_diagonal,TernaryThetaCoordinates.majorant_coordinates]
  simp
  ring

lemma gaussian_diagonal (χ : DirichletCharacter ℂ q) (v : ℝ) (z : ℍ) :
    gaussian χ v (diagonal (q:=q)) z=
      ((2*z.re/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*(z.re/z.im)^2)):ℝ) := by
  rw [gaussian,negative_diagonal,majorant_diagonal]
  have hχ : χ (((diagonal (q:=q)).val 0:ℤ):ZMod q)=1 := by simp [diagonal]
  rw [hχ,one_mul,Complex.ofReal_mul]

/-- An integral SL₂ matrix fixing the literal split diagonal is central. -/
lemma integral_diagonal_stabilizer (g : SL(2,ℤ)) (hg : conjugate g ![1,0,0]=![1,0,0]) :
    g=1 ∨ g= -1 := by
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [conjugate] at h0 h1 h2
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  have had : g 0 0*g 1 1=1 := by linarith
  have ha : g 0 0≠0 := left_ne_zero_of_mul_eq_one had
  have hd' : g 1 1≠0 := right_ne_zero_of_mul_eq_one had
  have hb := h1.resolve_left ha
  have hc := h2.resolve_right hd'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one had with hp|hm
  · have hd1 : g 1 1=1 := by simpa only [hp,one_mul] using had
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp,hb,hc,hd1]
  · have hdm : g 1 1= -1 := by simpa only [hm,neg_one_mul,neg_eq_iff_eq_neg] using had
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm,hb,hc,hdm]

lemma effective_diagonal_stabilizer (g : group (q*q)) (hg : g • diagonal (q:=q)=diagonal) : g=1 := by
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  have hr := congrArg Subtype.val hg
  change effectiveReindex (q*q) 0 (projection (q*q) a) ![1,0,0]=![1,0,0] at hr
  rw [effectiveReindex_projection] at hr
  have hp := congrArg (TernaryThetaLattice.parameter (q*q)) hr
  rw [parameter_reindex] at hp
  have hc : conjugate a.val ![1,0,0]=![1,0,0] := by
    have h := congrArg Subtype.val hp
    simpa [TernaryThetaLattice.action,TernaryThetaLattice.parameter,TernaryThetaDualAction.principal] using h
  apply Subtype.ext
  exact (HyperbolicQuotient.effectiveProjection_eq_one_iff a.val).mpr (integral_diagonal_stabilizer a.val hc)

lemma stabilizer_diagonal : MulAction.stabilizer (group (q*q)) (diagonal (q:=q))=⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  exact effective_diagonal_stabilizer g hg

/-- The true effective diagonal stabilizer domain covers the whole upper half-plane almost everywhere. -/
lemma ae_diagonal_domain : ∀ᵐ z : ℍ,z∈RelativePrincipalDomain.domain (group (q*q))
    (MulAction.stabilizer (group (q*q)) (diagonal (q:=q))) := by
  filter_upwards [RelativePrincipalDomain.ae_covers (group (q*q))
    (MulAction.stabilizer (group (q*q)) (diagonal (q:=q)))] with z hz
  obtain ⟨k,hk⟩ := hz
  have he : k.val=1 := effective_diagonal_stabilizer k.val k.property
  change k.val • z∈_ at hk
  simpa only [he,one_smul] using hk

/-- The actual split orbit period is an absolutely convergent integral over ALL of ℍ. -/
lemma diagonal_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀ (g : group (q*q)) (z : ℍ),F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (F z)*
      (((2*z.re/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*(z.re/z.im)^2)):ℝ):ℂ)) ∧
    orbitPeriod χ 1 F v (diagonal (q:=q))=
      ∫ z : ℍ,star (F z)*(((2*z.re/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*(z.re/z.im)^2)):ℝ):ℂ) := by
  have h := (orbit_period χ 1 F hF hd hI (diagonal (q:=q)) v hv).1
  have hm : (volume : Measure ℍ).restrict (RelativePrincipalDomain.domain (group (q*q))
      (MulAction.stabilizer (group (q*q)) (diagonal (q:=q))))=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_diagonal_domain (q:=q))
  constructor
  · rw [IntegrableOn,hm] at h
    simpa only [gaussian_diagonal] using h
  · unfold orbitPeriod
    rw [hm]
    simp only [gaussian_diagonal]

end DirichletWeylBound.TernaryThetaRamifiedSplitGeometry
