module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeKernelReindex

set_option maxSynthPendingDepth 3

/-!
# EQ-T3, step (U): abstract unfolding over a finite-index subgroup (pure measure theory)

No modular forms here.  `HyperbolicQuotient.subgroupDomain H` is `⋃_i (out i)⁻¹ • fdo` (a fundamental domain of
`H ≤ EffectiveModular`), hence unfolding a coset sum over `fdo` gives the integral over `subgroupDomain H`;
and the dilation `τ ↦ p²τ` is a measure-preserving embedding of `ℍ`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane MeasureTheory HyperbolicQuotient
open scoped MatrixGroups Pointwise

private theorem pieces_disjoint (H : Subgroup EffectiveModular) :
    Pairwise (Function.onFun Disjoint fun i : EffectiveModular ⧸ H =>
      (Quotient.out i : EffectiveModular)⁻¹ • ModularGroup.fdo) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  apply hij
  have hxy' : (Quotient.out j : EffectiveModular)⁻¹ • y = (Quotient.out i : EffectiveModular)⁻¹ • x := hxy
  have h1 : ((Quotient.out j : EffectiveModular) * (Quotient.out i)⁻¹) • x ∈ ModularGroup.fdo := by
    rw [mul_smul, ← hxy']; simpa using hy
  have h2 := effective_eq_one_of_fdo hx h1
  have h3 : (Quotient.out j : EffectiveModular) = Quotient.out i := by
    simpa [mul_inv_eq_one] using h2
  exact Quotient.out_injective h3.symm

private theorem piece_integral (H : Subgroup EffectiveModular) (i : EffectiveModular ⧸ H)
    (f : UpperHalfPlane → ℂ) :
    ∫ τ in (Quotient.out i : EffectiveModular)⁻¹ • ModularGroup.fdo, f τ =
      ∫ τ in ModularGroup.fdo, f ((Quotient.out i : EffectiveModular)⁻¹ • τ) := by
  change ∫ τ in (fun z : UpperHalfPlane => (Quotient.out i : EffectiveModular)⁻¹ • z) '' ModularGroup.fdo, f τ = _
  exact (measurePreserving_smul (Quotient.out i : EffectiveModular)⁻¹ volume).setIntegral_image_emb
    (measurableEmbedding_const_smul _) f _

private theorem piece_integrableOn (H : Subgroup EffectiveModular) (i : EffectiveModular ⧸ H)
    (f : UpperHalfPlane → ℂ) :
    IntegrableOn f ((Quotient.out i : EffectiveModular)⁻¹ • ModularGroup.fdo) ↔
      IntegrableOn (fun τ => f ((Quotient.out i : EffectiveModular)⁻¹ • τ)) ModularGroup.fdo := by
  change IntegrableOn f ((fun z : UpperHalfPlane => (Quotient.out i : EffectiveModular)⁻¹ • z) '' ModularGroup.fdo) ↔ _
  exact (measurePreserving_smul (Quotient.out i : EffectiveModular)⁻¹ volume).integrableOn_image
    (measurableEmbedding_const_smul _)

private theorem piece_meas (H : Subgroup EffectiveModular) (i : EffectiveModular ⧸ H) :
    MeasurableSet ((Quotient.out i : EffectiveModular)⁻¹ • ModularGroup.fdo) :=
  ModularGroup.isOpen_fdo.measurableSet.const_smul _

/-- **(U1) Unfolding.**  For a finite-index subgroup `H` of the effective modular group and `f` integrable on
`subgroupDomain H`: `∫_{subgroupDomain H} f = Σ_{i ∈ G⧸H} ∫_{fdo} f((out i)⁻¹ τ)`.
Proof: `subgroupDomain H = ⋃_i (out i)⁻¹ • fdo` with a.e.-disjoint pieces (`subgroupDomain_fundamental`,
`ModularGroup.fdo` fundamental for `EffectiveModular`: `fdo_fundamental`), and `measurePreserving_smul`
(`setIntegral_image_emb`) on each piece. -/
theorem setIntegral_subgroupDomain_eq_sum (H : Subgroup EffectiveModular) [Fintype (EffectiveModular ⧸ H)]
    {f : UpperHalfPlane → ℂ} (hf : IntegrableOn f (subgroupDomain H)) :
    ∫ τ in subgroupDomain H, f τ =
      ∑ i : EffectiveModular ⧸ H, ∫ τ in ModularGroup.fdo, f ((Quotient.out i)⁻¹ • τ) := by
  have hU : subgroupDomain H = ⋃ i : EffectiveModular ⧸ H, (Quotient.out i : EffectiveModular)⁻¹ • ModularGroup.fdo := rfl
  rw [hU] at hf ⊢
  rw [integral_iUnion (piece_meas H) (pieces_disjoint H) hf, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => piece_integral H i f

/-- Integrability counterpart of (U1): `f` is integrable on `subgroupDomain H` as soon as every translate
`τ ↦ f((out i)⁻¹ τ)` is integrable on `fdo`. -/
theorem integrableOn_subgroupDomain (H : Subgroup EffectiveModular) [Fintype (EffectiveModular ⧸ H)]
    {f : UpperHalfPlane → ℂ}
    (hf : ∀ i : EffectiveModular ⧸ H, IntegrableOn (fun τ => f ((Quotient.out i)⁻¹ • τ)) ModularGroup.fdo) :
    IntegrableOn f (subgroupDomain H) := by
  have hU : subgroupDomain H = ⋃ i : EffectiveModular ⧸ H, (Quotient.out i : EffectiveModular)⁻¹ • ModularGroup.fdo := rfl
  rw [hU, integrableOn_finite_iUnion]
  exact fun i => (piece_integrableOn H i f).mpr (hf i)

/-- `diag(p², 1)` as an element of `GL(2,ℝ)`. -/
def upMatrix (p : ℕ) [Fact p.Prime] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![((p:ℝ)^2), 1]) (by
    simp [Matrix.det_fin_two]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

theorem upMatrix_smul (p : ℕ) [Fact p.Prime] (τ : UpperHalfPlane) :
    upMatrix p • τ = AffinePrimeKernelReindex.up p τ := by
  apply UpperHalfPlane.ext
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hd : 0 < (upMatrix p).det.val := by
    simp [upMatrix, Matrix.det_fin_two]
    exact pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) 2
  have hσ : UpperHalfPlane.σ (upMatrix p) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ; rw [if_pos hd]
  rw [UpperHalfPlane.coe_smul, hσ]
  simp [upMatrix, UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom,
    AffinePrimeKernelReindex.up, ThetaPrimeRealScaling.point, Matrix.diagonal]

/-- The dilation `τ ↦ p²τ` preserves the hyperbolic measure (`dx dy / y²` scales by `p⁴ / p⁴`). -/
theorem measurePreserving_up (p : ℕ) [Fact p.Prime] :
    MeasurePreserving (AffinePrimeKernelReindex.up p) volume volume := by
  have h := measurePreserving_smul (upMatrix p) (volume : Measure UpperHalfPlane)
  have e : (fun τ : UpperHalfPlane => upMatrix p • τ) = AffinePrimeKernelReindex.up p :=
    funext (upMatrix_smul p)
  rwa [e] at h

/-- The dilation `τ ↦ p²τ` is a measurable embedding of `ℍ`. -/
theorem measurableEmbedding_up (p : ℕ) [Fact p.Prime] :
    MeasurableEmbedding (AffinePrimeKernelReindex.up p) := by
  have h := measurableEmbedding_const_smul (α := UpperHalfPlane) (upMatrix p)
  have e : (fun τ : UpperHalfPlane => upMatrix p • τ) = AffinePrimeKernelReindex.up p :=
    funext (upMatrix_smul p)
  rwa [e] at h

/-- Change of variables `τ' = p² τ`. -/
theorem setIntegral_image_up (p : ℕ) [Fact p.Prime] (D : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ) :
    ∫ τ in AffinePrimeKernelReindex.up p '' D, f τ =
      ∫ τ in D, f (AffinePrimeKernelReindex.up p τ) :=
  (measurePreserving_up p).setIntegral_image_emb (measurableEmbedding_up p) f D

end DirichletWeylBound.POS.Equiv
