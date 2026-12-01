module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourceUnitary
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorTranslation TernaryThetaRectangularVectorIsometry
open TernaryThetaAffineSourceSpace

/-- Squared norm for the actual finite Hermitian component space. -/
def normSq {R : Type*} [Fintype R] (U : R→ℂ) : ℝ := ∑r,‖U r‖^2

lemma normSq_eq_zero {R : Type*} [Fintype R] (U : R→ℂ) : normSq U=0 ↔ U=0 := by
  constructor
  · intro h
    funext r
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun s _=>sq_nonneg ‖U s‖)).mp h r (Finset.mem_univ r)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro rfl
    simp [normSq]

lemma norm_preserving_injective {R : Type*} [Fintype R] (L : (R→ℂ) →ₗ[ℂ] (R→ℂ))
    (hL : ∀U,normSq (L U)=normSq U) : Function.Injective L := by
  intro U V h
  have he : L (U-V)=0 := by rw [map_sub,h,sub_self]
  have hz : normSq (U-V)=0 := by rw [←hL,he];simp [normSq]
  exact sub_eq_zero.mp ((normSq_eq_zero (U-V)).mp hz)

/-- Positive square root of the exact cardinality of the discriminant space. -/
def normalizer (N : ℕ) : ℝ := Real.sqrt (2*(width N:ℝ)^2*(period N:ℝ)^2)

lemma normalizer_pos (N : ℕ) [NeZero N] : 0<normalizer N := by
  have hM : 0<(width N:ℝ) := by exact_mod_cast NeZero.pos (width N)
  have hR : 0<(period N:ℝ) := by exact_mod_cast NeZero.pos (period N)
  exact Real.sqrt_pos.mpr (by positivity)

lemma normalizer_sq (N : ℕ) : normalizer N^2=2*(width N:ℝ)^2*(period N:ℝ)^2 :=
  Real.sq_sqrt (by positivity)

/-- Unitary normalization of the exact positive Fourier synthesis matrix. -/
def unitaryS (N : ℕ) [NeZero N] : (Residues (width N) (period N)→ℂ) →ₗ[ℂ]
    (Residues (width N) (period N)→ℂ) := (normalizer N:ℂ)⁻¹ • S N

lemma unitaryS_normSq (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) :
    normSq (unitaryS N U)=normSq U := by
  change (∑r,‖(normalizer N:ℂ)⁻¹*transform (width N) (period N) U r‖^2)=_
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (normalizer_pos N),mul_pow]
  rw [←Finset.mul_sum,transform_norm_sq,inv_pow,normalizer_sq]
  have hn := (normalizer_pos N).ne'
  have hh : 2*(width N:ℝ)^2*(period N:ℝ)^2≠0 := by rw [←normalizer_sq];exact pow_ne_zero 2 hn
  rw [←mul_assoc,inv_mul_cancel₀ hh,one_mul]
  rfl

lemma T_normSq (N : ℕ) [NeZero N] (U : Residues (width N) (period N)→ℂ) : normSq (T N U)=normSq U := by
  unfold normSq
  apply Finset.sum_congr rfl
  intro r _
  change ‖tPhase (width N) (period N) r*U r‖^2=‖U r‖^2
  have he : ‖tPhase (width N) (period N) r‖=1 := by
    simp [tPhase,TernaryThetaCosetTranslation.e,Complex.norm_exp]
  rw [norm_mul,he,one_mul]

lemma unitaryS_mem (N : ℕ) [NeZero N] {U : Residues (width N) (period N)→ℂ} (hU : U∈fixed N) :
    unitaryS N U∈fixed N := (fixed N).smul_mem _ (S_mem_fixed N hU)

/-- Genuine normalized S endomorphism of the actual source-fixed finite space. -/
def fixedS (N : ℕ) [NeZero N] : fixed N →ₗ[ℂ] fixed N :=
  (unitaryS N).restrict (fun _ h=>unitaryS_mem N h)

def fixedT (N : ℕ) [NeZero N] : fixed N →ₗ[ℂ] fixed N :=
  (T N).restrict (fun _ h=>T_mem_fixed N h)

lemma fixedS_bijective (N : ℕ) [NeZero N] : Function.Bijective (fixedS N) := by
  have hi : Function.Injective (fixedS N) := by
    intro U V h
    apply Subtype.ext
    exact norm_preserving_injective (unitaryS N) (unitaryS_normSq N) (congrArg Subtype.val h)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

lemma fixedT_bijective (N : ℕ) [NeZero N] : Function.Bijective (fixedT N) := by
  have hi : Function.Injective (fixedT N) := by
    intro U V h
    apply Subtype.ext
    exact norm_preserving_injective (T N) (T_normSq N) (congrArg Subtype.val h)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- Actual finite linear equivalences, with norm preservation stated below. -/
def SEquiv (N : ℕ) [NeZero N] : fixed N ≃ₗ[ℂ] fixed N := LinearEquiv.ofBijective (fixedS N) (fixedS_bijective N)
def TEquiv (N : ℕ) [NeZero N] : fixed N ≃ₗ[ℂ] fixed N := LinearEquiv.ofBijective (fixedT N) (fixedT_bijective N)

lemma SEquiv_normSq (N : ℕ) [NeZero N] (U : fixed N) : normSq (SEquiv N U).val=normSq U.val :=
  unitaryS_normSq N U.val

lemma TEquiv_normSq (N : ℕ) [NeZero N] (U : fixed N) : normSq (TEquiv N U).val=normSq U.val := T_normSq N U.val

end DirichletWeylBound.TernaryThetaAffineSourceUnitary
