module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationSourceDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTilePolynomialGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicProductBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FinitePermutationSourceGradient
open UpperHalfPlane Complex CompactQuotientGreen HyperbolicProductBounds
open FiniteTileDecayPairing CompactPoincareSeries
open scoped ContDiff
variable {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R))

lemma scaled_project (F : R → ℍ → ℂ)
    (hF : ∀ r, ContDiffOn ℝ 1 (coord (F r)) upper) (r : R) (v : ℂ) (z : ℍ) :
    scaledDerivative (fun z => FinitePermutationProjector.project H (fun s => F s z) r) v z =
      FinitePermutationProjector.project H (fun s => scaledDerivative (F s) v z) r := by
  have hd (g : H) : DifferentiableAt ℝ (coord (F (g.val r))) (z:ℂ) :=
    ((hF (g.val r)).contDiffAt (CompactEuclideanGreen.upper_open.mem_nhds z.im_pos)).differentiableAt (by norm_num)
  have h := (HasFDerivAt.sum (u := Finset.univ) (fun g _ => (hd g).hasFDerivAt)).const_mul (Fintype.card H:ℂ)⁻¹
  change (z.im:ℂ) * fderiv ℝ (fun w => (Fintype.card H:ℂ)⁻¹ * ∑ g : H, coord (F (g.val r)) w) z v = _
  have he : (fun w => (Fintype.card H:ℂ)⁻¹ * ∑ g : H, coord (F (g.val r)) w) =
      (fun w => (Fintype.card H:ℂ)⁻¹ * (∑ g : H, coord (F (g.val r))) w) := by
    simp only [Finset.sum_apply]
  rw [he,h.fderiv]
  simp only [FinitePermutationProjector.project,scaledDerivative,CompactEuclideanGreen.D,smul_apply,sum_apply,smul_eq_mul,
    ←Finset.mul_sum]
  ring

lemma polynomial_project (F : R → ℍ → ℂ) (k : ℕ)
    (hF : ∀ r, PolynomialGrowth (F r) k) (r : R) :
    PolynomialGrowth (fun z => FinitePermutationProjector.project H (fun s => F s z) r) k := by
  intro σ
  choose C hC h using fun g : H => hF (g.val r) σ
  refine ⟨‖(Fintype.card H:ℂ)⁻¹‖ * ∑ g : H, C g,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun g _ => hC g)),?_⟩
  intro z hx hy
  change ‖(Fintype.card H:ℂ)⁻¹ * ∑ g : H, F (g.val r) (σ • z)‖ ≤ _
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∑ g : H, ‖F (g.val r) (σ • z)‖ := norm_sum_le _ _
    _ ≤ ∑ g : H, C g*z.im^k := Finset.sum_le_sum (fun g _ => h g z hx hy)
    _ = _ := by rw [Finset.sum_mul]

end DirichletWeylBound.FinitePermutationSourceGradient
