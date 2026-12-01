module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralSplitConjugacy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedShearGeometry
open UpperHalfPlane Matrix MeasureTheory Set CongruenceSubgroup
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryTraceZero
open TernaryThetaRamifiedOddCoefficient TernaryThetaRamifiedOddOrbitPeriods
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- The second integral split class in the literal original q²-lattice. -/
def shear : Fiber (q*q) 0 1 := ⟨![1,1,0],by
  rw [TernaryThetaZeroCoefficient.index_zero_coset]
  norm_num <;> right <;> rfl⟩

lemma point_shear : TernaryThetaCosetKernel.point (q*q) 0 (shear (q:=q))=![1,1,0] := by
  rw [TernaryThetaCosetRegularity.point_zero]
  ext i
  fin_cases i <;> norm_num [shear,TernaryGaussianLattice.real,TernaryThetaLattice.parameter] <;> right <;> rfl

lemma gaussian_shear (χ : DirichletCharacter ℂ q) (v : ℝ) (z : ℍ) :
    gaussian χ v (shear (q:=q)) z=
      (((2*z.re+1)/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*((z.re+1/2)/z.im)^2)):ℝ) := by
  have hn : TernaryThetaOddSchwartz.negative z ![1,1,0]=(2*z.re+1)/z.im := by
    simp [TernaryThetaOddSchwartz.negative_formula]
    ring
  have hm : TernaryThetaMajorant.majorant z ![1,1,0]=1+2*((z.re+1/2)/z.im)^2 := by
    rw [TernaryThetaCoordinates.majorant_coordinates]
    simp
    field_simp
    ring
  have hχ : χ (((shear (q:=q)).val 0:ℤ):ZMod q)=1 := by simp [shear]
  rw [gaussian,point_shear,hn,hm,hχ,one_mul,Complex.ofReal_mul]

lemma integral_shear_stabilizer (g : SL(2,ℤ)) (hg : conjugate g ![1,1,0]=![1,1,0]) :
    g=1 ∨ g= -1 := by
  have H := congrArg (matrix (R:=ℤ)) hg
  rw [matrix_conjugate] at H
  have H' := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ=>m*(g:Matrix (Fin 2) (Fin 2) ℤ)) H
  simp only [Matrix.mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,mul_one] at H'
  have hc := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ=>m 0 0) H'
  have hb := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ=>m 0 1) H'
  simp [TernaryTraceZero.matrix,Matrix.mul_apply,Fin.sum_univ_two] at hc hb
  have hc0 : g 1 0=0 := by omega
  have hd := g.property
  rw [Matrix.det_fin_two,hc0,mul_zero,sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with hp|hm
  · have hd1 : g 1 1=1 := by simpa only [hp,one_mul] using hd
    have hb0 : g 0 1=0 := by rw [hp,hd1] at hb;omega
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp,hb0,hc0,hd1]
  · have hdm : g 1 1= -1 := by simpa only [hm,neg_one_mul,neg_eq_iff_eq_neg] using hd
    have hb0 : g 0 1=0 := by rw [hm,hdm] at hb;omega
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm,hb0,hc0,hdm]

/-- Every integral norm-one trace-zero matrix has precisely the central integral stabilizer. -/
lemma integral_split_stabilizer (v : Fin 3→ℤ) (hv : quadratic v=1)
    (g : SL(2,ℤ)) (hg : conjugate g v=v) : g=1 ∨ g= -1 := by
  obtain ⟨a,e,he,hav⟩ := IntegralSplitConjugacy.two_classes v hv
  have H : conjugate (a⁻¹*g*a) ![1,e,0]=![1,e,0] := by
    simp only [conjugate_mul]
    rw [hav,hg,←hav,←conjugate_mul,inv_mul_cancel,conjugate_one]
  have hc : a⁻¹*g*a=1 ∨ a⁻¹*g*a= -1 := by
    rcases he with rfl|rfl
    · exact TernaryThetaRamifiedSplitGeometry.integral_diagonal_stabilizer _ H
    · exact integral_shear_stabilizer _ H
  rcases hc with hc|hc
  · left
    have hh := congrArg (fun x : SL(2,ℤ)=>a*x*a⁻¹) hc
    simpa [mul_assoc] using hh
  · right
    have hh := congrArg (fun x : SL(2,ℤ)=>a*x*a⁻¹) hc
    simpa [mul_assoc] using hh

lemma effective_shear_stabilizer (g : group (q*q)) (hg : g • shear (q:=q)=shear) : g=1 := by
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  have hr := congrArg Subtype.val hg
  change effectiveReindex (q*q) 0 (projection (q*q) a) ![1,1,0]=![1,1,0] at hr
  rw [effectiveReindex_projection] at hr
  have hp := congrArg (TernaryThetaLattice.parameter (q*q)) hr
  rw [parameter_reindex] at hp
  have hc : conjugate a.val ![1,1,0]=![1,1,0] := by
    have h := congrArg Subtype.val hp
    simpa [TernaryThetaLattice.action,TernaryThetaLattice.parameter,TernaryThetaDualAction.principal] using h
  apply Subtype.ext
  exact (HyperbolicQuotient.effectiveProjection_eq_one_iff a.val).mpr (integral_shear_stabilizer a.val hc)

/-- The second class cannot be omitted from the original all-effective-orbit sum. -/
lemma not_diagonal_orbit (g : group (q*q)) :
    g • TernaryThetaRamifiedSplitGeometry.diagonal (q:=q)≠shear := by
  intro hg
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  have hr := congrArg Subtype.val hg
  change effectiveReindex (q*q) 0 (projection (q*q) a) ![1,0,0]=![1,1,0] at hr
  rw [effectiveReindex_projection] at hr
  have hp := congrArg (TernaryThetaLattice.parameter (q*q)) hr
  rw [parameter_reindex] at hp
  apply IntegralSplitConjugacy.classes_distinct a.val
  have h := congrArg Subtype.val hp
  simpa [TernaryThetaLattice.action,TernaryThetaLattice.parameter,TernaryThetaDualAction.principal] using h

lemma ae_shear_domain : ∀ᵐ z : ℍ,z∈RelativePrincipalDomain.domain (group (q*q))
    (MulAction.stabilizer (group (q*q)) (shear (q:=q))) := by
  filter_upwards [RelativePrincipalDomain.ae_covers (group (q*q))
    (MulAction.stabilizer (group (q*q)) (shear (q:=q)))] with z hz
  obtain ⟨k,hk⟩ := hz
  have he : k.val=1 := effective_shear_stabilizer k.val k.property
  change k.val • z∈_ at hk
  simpa only [he,one_smul] using hk

/-- The true second split orbit is an absolutely convergent shifted Gaussian integral. -/
lemma shear_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀ (g : group (q*q)) (z : ℍ),F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (F z)*
      ((((2*z.re+1)/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*((z.re+1/2)/z.im)^2)):ℝ):ℂ)) ∧
    orbitPeriod χ 1 F v (shear (q:=q))=
      ∫ z : ℍ,star (F z)*
        ((((2*z.re+1)/z.im)*Real.exp (-(2*Real.pi*v)*(1+2*((z.re+1/2)/z.im)^2)):ℝ):ℂ) := by
  have h := (orbit_period χ 1 F hF hd hI (shear (q:=q)) v hv).1
  have hm : (volume : Measure ℍ).restrict (RelativePrincipalDomain.domain (group (q*q))
      (MulAction.stabilizer (group (q*q)) (shear (q:=q))))=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_shear_domain (q:=q))
  constructor
  · rw [IntegrableOn,hm] at h
    simpa only [gaussian_shear] using h
  · unfold orbitPeriod
    rw [hm]
    simp only [gaussian_shear]

end DirichletWeylBound.TernaryThetaRamifiedShearGeometry
