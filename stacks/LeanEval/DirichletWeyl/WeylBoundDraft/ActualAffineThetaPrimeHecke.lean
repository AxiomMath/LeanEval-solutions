module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeKernelFilter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualAffineThetaPrimeHecke
open UpperHalfPlane AffinePrimeSupport AffinePrimeKernels AffinePrimeKernelReindex AffinePrimeKernelFilter
open PrimeHeckeRepresentatives ThetaPrimeQuadraticFilter
variable (p : ℕ) [Fact p.Prime] {N : ℕ} (h : p.Coprime (2*N)) (r : ZMod (2*N))

/-- Quadratic-character weighted even family, with the original real normalization. -/
def evenTwist (z τ : ℍ) : ℂ := (Real.sqrt τ.im:ℂ)*evenTwistRaw p r z τ
/-- Quadratic-character weighted odd family, with the original real normalization. -/
def oddTwist (z τ : ℍ) : ℂ := ((τ.im^(3/2:ℝ):ℝ):ℂ)*oddTwistRaw p r z τ

/-- Exact finite-source Hecke identity on the genuine affine residue family, even test. -/
lemma even_sum (hp2 : p≠2) (z τ : ℍ) :
    (∑ i : Index p,even N r (PrimeHeckeAction.real p i • z) τ)=
      even N ((residuePerm p h).symm r) z (up p τ)+
      (p:ℂ)⁻¹*(∑ b : ZMod (p^2),even N (residuePerm p h r) z (target (p^2) b τ))+
      evenTwist p r z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : (∑ i : Index p,even N r (PrimeHeckeAction.real p i • z) τ)=
      (Real.sqrt τ.im:ℂ)*(∑ i : Index p,evenRaw N r (PrimeHeckeAction.real p i • z) τ) := by
    simp only [even,Finset.mul_sum]
  rw [hl,even_raw_source p h r hp2,even_up,even_target_sum]
  change (Real.sqrt τ.im:ℂ)*(evenFiltered p N (residuePerm p h r) z τ+evenTwistRaw p r z τ+
    (p:ℂ)*evenRaw N ((residuePerm p h).symm r) z (up p τ))=_
  dsimp [evenTwist]
  field_simp
  ring

/-- Exact finite-source Hecke identity on the genuine affine residue family, odd test. -/
lemma odd_sum [NeZero N] (hp2 : p≠2) (z τ : ℍ) :
    (∑ i : Index p,odd N r (PrimeHeckeAction.real p i • z) τ)=
      (p:ℂ)⁻¹*odd N ((residuePerm p h).symm r) z (up p τ)+
      (∑ b : ZMod (p^2),odd N (residuePerm p h r) z (target (p^2) b τ))+
      oddTwist p r z τ := by
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : (∑ i : Index p,odd N r (PrimeHeckeAction.real p i • z) τ)=
      ((τ.im^(3/2:ℝ):ℝ):ℂ)*(∑ i : Index p,oddRaw N r (PrimeHeckeAction.real p i • z) τ) := by
    simp only [odd,Finset.mul_sum]
  rw [hl,odd_raw_source p h r hp2,odd_up,odd_target_sum]
  change ((τ.im^(3/2:ℝ):ℝ):ℂ)*((p:ℂ)⁻¹*oddFiltered p N (residuePerm p h r) z τ+oddTwistRaw p r z τ+
    (p:ℂ)^2*oddRaw N ((residuePerm p h).symm r) z (up p τ))=_
  dsimp [oddTwist]
  field_simp
  ring

include h in
lemma trivial_weight (i : Index p) : PrimeHeckeCovariance.weight p (1 : DirichletCharacter ℂ N) i=1 := by
  have hpN : p.Coprime N := h.of_dvd_right (dvd_mul_left N 2)
  induction i using OnePoint.rec with
  | infty =>
    rw [PrimeHeckeCovariance.weight_infty,inv_one,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime p N).mpr hpN),one_pow]
  | coe b => exact PrimeHeckeCovariance.weight_coe p _ b

/-- Literal p^(-1/2)-normalized source Hecke action, with its exact trivial-character weight. -/
lemma even_apply (hp2 : p≠2) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) (fun z=>even N r z τ) z=
      (Real.sqrt p:ℂ)⁻¹*(even N ((residuePerm p h).symm r) z (up p τ)+
      (p:ℂ)⁻¹*(∑ b : ZMod (p^2),even N (residuePerm p h r) z (target (p^2) b τ))+
      evenTwist p r z τ) := by
  simp only [PrimeHeckeAction.apply,PrimeHeckeAction.sum,trivial_weight p h,one_mul]
  rw [even_sum p h r hp2]

lemma odd_apply [NeZero N] (hp2 : p≠2) (z τ : ℍ) :
    PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ N) (fun z=>odd N r z τ) z=
      (Real.sqrt p:ℂ)⁻¹*((p:ℂ)⁻¹*odd N ((residuePerm p h).symm r) z (up p τ)+
      (∑ b : ZMod (p^2),odd N (residuePerm p h r) z (target (p^2) b τ))+
      oddTwist p r z τ) := by
  simp only [PrimeHeckeAction.apply,PrimeHeckeAction.sum,trivial_weight p h,one_mul]
  rw [odd_sum p h r hp2]

end DirichletWeylBound.ActualAffineThetaPrimeHecke
