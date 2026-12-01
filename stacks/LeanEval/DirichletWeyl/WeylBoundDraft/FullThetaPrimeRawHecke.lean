module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeProjectedMultiplicity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeRawHecke
open UpperHalfPlane PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceSpace
open FullThetaPrimeFiber FullThetaPrimeKernels FullThetaPrimeTests FullThetaPrimeScalar FullThetaPrimeResidue
open TernaryThetaSchwartz TernaryThetaOddSchwartz AffinePrimeKernelReindex
variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2*N))

lemma even_raw_source (hp2 : p≠2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ i : Index p,evenRaw N r (PrimeHeckeAction.real p i • z) τ)=
      project N (sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>gaussian z (down p τ) (parameter N v))))
        (scalar p N h (delta p N h r))+
      evenTwistRaw N p (delta p N h r) z τ+
      (p:ℂ)*evenRaw N ((scalar p N h).symm (delta p N h r)) z (up p τ) := by
  let f : (Fin 3→ℤ)→ℂ := fun v=>gaussian z τ ((p:ℝ)⁻¹ • parameter N v)
  have hf (s : Residues (width N) (period N)) : Summable (fun v : Fiber N s=>f v.val) := by
    simpa only [f,FullThetaPrimeTests.gaussian_down] using summable_gaussian N s z (down p τ)
  have he:=FullThetaPrimeProjectedMultiplicity.sum_formula p N h hp2 r f hf
  have hl : (∑ i : Index p,evenRaw N r (PrimeHeckeAction.real p i • z) τ)=
      ∑ i : Index p,project N (sum N (fun v=>f (FullThetaPrimeBranch.backward p N v i))) r := by
    simp only [evenRaw,FullThetaPrimeTests.gaussian_source,f]
  rw [hl,he]
  have hlow : FullThetaPrimeMultiplicity.filtered p N f=
      FullThetaPrimeMultiplicity.filtered p N (fun v=>gaussian z (down p τ) (parameter N v)) := by
    funext v
    simp only [FullThetaPrimeMultiplicity.filtered,f,FullThetaPrimeTests.gaussian_down]
  have hmid : (fun v=>FullThetaPrimeMultiplicity.character p N v*f ((p:ℤ) • v))=
      (fun v=>FullThetaPrimeMultiplicity.character p N v*gaussian z τ (parameter N v)) := by
    funext v
    simp only [f,parameter_scale_cancel]
  have hhigh : (fun v=>f ((p:ℤ) • ((p:ℤ) • v)))=
      (fun v=>gaussian z (up p τ) (parameter N v)) := by
    funext v
    dsimp only [f]
    rw [parameter_scale_cancel,parameter_smul,Int.cast_natCast,FullThetaPrimeTests.gaussian_up]
  rw [hlow,hmid,hhigh]
  rfl

lemma odd_raw_source (hp2 : p≠2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ i : Index p,oddRaw N r (PrimeHeckeAction.real p i • z) τ)=
      (p:ℂ)⁻¹*project N (sum N (FullThetaPrimeMultiplicity.filtered p N (fun v=>test z (down p τ) (parameter N v))))
        (scalar p N h (delta p N h r))+
      oddTwistRaw N p (delta p N h r) z τ+
      (p:ℂ)^2*oddRaw N ((scalar p N h).symm (delta p N h r)) z (up p τ) := by
  let f : (Fin 3→ℤ)→ℂ := fun v=>test z τ ((p:ℝ)⁻¹ • parameter N v)
  have hf (s : Residues (width N) (period N)) : Summable (fun v : Fiber N s=>f v.val) := by
    simpa only [f,FullThetaPrimeTests.test_down] using (summable_test N s z (down p τ)).mul_left (p:ℂ)⁻¹
  have he:=FullThetaPrimeProjectedMultiplicity.sum_formula p N h hp2 r f hf
  have hl : (∑ i : Index p,oddRaw N r (PrimeHeckeAction.real p i • z) τ)=
      ∑ i : Index p,project N (sum N (fun v=>f (FullThetaPrimeBranch.backward p N v i))) r := by
    simp only [oddRaw,FullThetaPrimeTests.test_source,f]
  rw [hl,he]
  have hlow : FullThetaPrimeMultiplicity.filtered p N f=
      fun v=>(p:ℂ)⁻¹*FullThetaPrimeMultiplicity.filtered p N (fun w=>test z (down p τ) (parameter N w)) v := by
    funext v
    simp only [FullThetaPrimeMultiplicity.filtered,f,FullThetaPrimeTests.test_down]
    split_ifs <;> simp
  have hmid : (fun v=>FullThetaPrimeMultiplicity.character p N v*f ((p:ℤ) • v))=
      (fun v=>FullThetaPrimeMultiplicity.character p N v*test z τ (parameter N v)) := by
    funext v
    simp only [f,parameter_scale_cancel]
  have hhigh : (fun v=>f ((p:ℤ) • ((p:ℤ) • v)))=
      (fun v=>(p:ℂ)*test z (up p τ) (parameter N v)) := by
    funext v
    dsimp only [f]
    rw [parameter_scale_cancel,parameter_smul,Int.cast_natCast,FullThetaPrimeTests.test_up]
  rw [hlow,hmid,hhigh,project_sum_mul,project_sum_mul]
  change _+_+(p:ℂ)*((p:ℂ)*oddRaw N _ z (up p τ))=_
  simp only [FullThetaPrimeKernels.oddTwistRaw]
  ring

end DirichletWeylBound.FullThetaPrimeRawHecke
