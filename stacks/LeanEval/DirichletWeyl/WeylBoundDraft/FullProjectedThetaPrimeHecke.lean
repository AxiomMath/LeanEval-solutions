module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeRawHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeKernelFilter
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeRationalNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineThetaPrimeHecke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullProjectedThetaPrimeHecke
open UpperHalfPlane PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant TernaryThetaAffineProjectedKernels
open FullThetaPrimeScalar FullThetaPrimeResidue FullThetaPrimeKernels FullThetaPrimeKernelFilter
open AffinePrimeKernelReindex FullThetaPrimeFilter
variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2*N))

/-- Genuine even full-vector Hecke identity, retaining the actual determinant-p residue action. -/
lemma even_sum (hp2 : p≠2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ i : Index p,even N r (PrimeHeckeAction.real p i • z) τ)=
      even N ((scalar p N h).symm (delta p N h r)) z (up p τ)+
      (p:ℂ)⁻¹*(∑ b : ZMod (p^2),even N (scalar p N h (delta p N h r)) z (target N (p^2) b τ))+
      evenTwist N p (delta p N h r) z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : (∑ i : Index p,even N r (PrimeHeckeAction.real p i • z) τ)=
      (Real.sqrt τ.im:ℂ)*(∑ i : Index p,evenRaw N r (PrimeHeckeAction.real p i • z) τ) := by
    simp only [even_normalized,Finset.mul_sum]
  rw [hl,FullThetaPrimeRawHecke.even_raw_source p N h hp2 r,even_up,even_target_sum]
  change (Real.sqrt τ.im:ℂ)*(evenFiltered p N (scalar p N h (delta p N h r)) z τ+
    evenTwistRaw N p (delta p N h r) z τ+(p:ℂ)*evenRaw N ((scalar p N h).symm (delta p N h r)) z (up p τ))=_
  dsimp [evenTwist]
  field_simp
  ring

/-- Genuine odd full-vector Hecke identity, with both original kernel normalizations. -/
lemma odd_sum (hp2 : p≠2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    (∑ i : Index p,odd N r (PrimeHeckeAction.real p i • z) τ)=
      (p:ℂ)⁻¹*odd N ((scalar p N h).symm (delta p N h r)) z (up p τ)+
      (∑ b : ZMod (p^2),odd N (scalar p N h (delta p N h r)) z (target N (p^2) b τ))+
      oddTwist N p (delta p N h r) z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : (∑ i : Index p,odd N r (PrimeHeckeAction.real p i • z) τ)=
      ((τ.im^(3/2:ℝ):ℝ):ℂ)*(∑ i : Index p,oddRaw N r (PrimeHeckeAction.real p i • z) τ) := by
    simp only [odd_normalized,Finset.mul_sum]
  rw [hl,FullThetaPrimeRawHecke.odd_raw_source p N h hp2 r,odd_up,odd_target_sum]
  change ((τ.im^(3/2:ℝ):ℝ):ℂ)*((p:ℂ)⁻¹*oddFiltered p N (scalar p N h (delta p N h r)) z τ+
    oddTwistRaw N p (delta p N h r) z τ+(p:ℂ)^2*oddRaw N ((scalar p N h).symm (delta p N h r)) z (up p τ))=_
  dsimp [oddTwist]
  field_simp
  ring

/-- Target vector Hecke expression is the actual derived sum, with no scalar eigenvalue assumed. -/
def evenTarget (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  (Real.sqrt p:ℂ)⁻¹*(even N ((scalar p N h).symm (delta p N h r)) z (up p τ)+
    (p:ℂ)⁻¹*(∑ b : ZMod (p^2),even N (scalar p N h (delta p N h r)) z (target N (p^2) b τ))+
    evenTwist N p (delta p N h r) z τ)

def oddTarget (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  (Real.sqrt p:ℂ)⁻¹*((p:ℂ)⁻¹*odd N ((scalar p N h).symm (delta p N h r)) z (up p τ)+
    (∑ b : ZMod (p^2),odd N (scalar p N h (delta p N h r)) z (target N (p^2) b τ))+
    oddTwist N p (delta p N h r) z τ)

lemma even_apply (hp2 : p≠2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) (fun z=>even N r z τ) z=evenTarget p N h r z τ := by
  simp only [PrimeHeckeAction.apply,PrimeHeckeAction.sum,ActualAffineThetaPrimeHecke.trivial_weight p h,one_mul]
  rw [even_sum p N h hp2]
  rfl

lemma odd_apply (hp2 : p≠2) (r : Residues (width N) (period N)) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) (fun z=>odd N r z τ) z=oddTarget p N h r z τ := by
  simp only [PrimeHeckeAction.apply,PrimeHeckeAction.sum,ActualAffineThetaPrimeHecke.trivial_weight p h,one_mul]
  rw [odd_sum p N h hp2]
  rfl

end DirichletWeylBound.FullProjectedThetaPrimeHecke
