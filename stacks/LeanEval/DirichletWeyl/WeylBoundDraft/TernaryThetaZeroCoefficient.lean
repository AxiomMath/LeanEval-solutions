module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOrbitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaZeroCoefficient
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaDual TernaryThetaDiscriminant TernaryThetaCosetArithmetic TernaryThetaCosetKernel
open TernaryThetaFrequency TernaryThetaKernelCoefficient TernaryThetaPrincipalDomain
open TernaryThetaEffectiveOrbits TernaryThetaFiberPeriods TernaryThetaDomainPairing

lemma representative_zero (N : ℕ) : representative N 0=0 := by
  ext i
  fin_cases i <;> simp [representative]

lemma index_zero_coset (N : ℕ) (w : Fin 3 → ℤ) :
    index N 0 w = w 0^2+(N:ℤ)*w 1*w 2 := by
  simp [index,representative_zero]

lemma frequency_zero_coset (N : ℕ) (n : ℤ) : frequency N 0 n=(n:ℝ) := by
  simp [frequency,representative_zero,realParameter,parameter,TernaryTraceZero.quadratic]

lemma point_zero (N : ℕ) : point N 0 0=0 := by
  ext i
  fin_cases i <;> simp [point,representative_zero,realParameter,parameter]

lemma gaussian_zero (N : ℕ) (v : ℝ) (z : ℍ) : gaussian N 0 v 0 z=1 := by
  simp [gaussian,point_zero,TernaryThetaMajorant.majorant,TernaryThetaMajorant.base,
    TernaryTraceZero.conjugate]

/-- The zero vector in the zero quadratic fiber; no isotropic contribution is dropped. -/
def zeroVector (N : ℕ) : Fiber N 0 0 := ⟨0,by simp [index_zero_coset]⟩

lemma zero_fixed (N : ℕ) [NeZero N] (g : group N) :
    g • zeroVector N=zeroVector N := by
  obtain ⟨a,rfl⟩ := projection_surjective N g
  apply Subtype.ext
  apply point_injective N 0
  change point N 0 (effectiveReindex N 0 (projection N a) 0)=point N 0 0
  rw [effectiveReindex_projection,TernaryThetaPrincipalInvariant.point_action,point_zero]
  ext i
  fin_cases i <;> simp [TernaryTraceZero.conjugate]

lemma stabilizer_zero (N : ℕ) [NeZero N] :
    MulAction.stabilizer (group N) (zeroVector N)=⊤ := by
  ext g
  simp only [MulAction.mem_stabilizer_iff,Subgroup.mem_top,iff_true]
  exact zero_fixed N g

lemma vectorPeriod_zero (N : ℕ) [NeZero N] (F : ℍ → ℂ) (v : ℝ) :
    vectorPeriod N F 0 v 0=∫ z in domain N, star (F z) := by
  simp only [vectorPeriod,gaussian_zero,mul_one]

/-- Exact zero Fourier coefficient: the zero vector and every nonzero isotropic
vector remain visible, without a vanishing or nonvanishing assumption. -/
lemma coefficient_zero (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (v : ℝ) (hv : 0 < v) :
    coefficient N 0 0 (TernaryThetaLift.lift N F 0) v hv =
      (coveringDegree N:ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ((∫ z in domain N, star (F z)) +
          ∑' w : Fiber N 0 0, if w=zeroVector N then 0 else vectorPeriod N F 0 v w) := by
  classical
  rw [coefficient_period N F hF 0 hd 0 v hv]
  congr 1
  have hs := (summable_vectorPeriod N F hF 0 hd v hv).subtype (fun w => index N 0 w=0)
  have hh := hs.tsum_eq_add_tsum_ite (zeroVector N)
  simpa only [Function.comp_apply,zeroVector,vectorPeriod_zero] using hh

end DirichletWeylBound.TernaryThetaZeroCoefficient
