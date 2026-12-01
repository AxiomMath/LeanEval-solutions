module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticZeroKloosterman
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NonquadraticInfinityGram
open Complex MeasureTheory CompactQuotientL2 PoincareDomainL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- Exact original same-infinity compact Gram. Nonprincipality removes every zero-zero geometric term. -/
theorem gram_eq (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (φ ψ : ℝ→ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Set.Icc a b) (hψs : Function.support ψ⊆Set.Icc c d) :
    PoincareGram.gram χ 0 0 φ ψ =
      ∫y in Set.Ioi (0:ℝ),φ y*conj (ψ y)/(y:ℂ)^2 := by
  rw [PoincareGram.gram_finite_expansion χ 0 0 φ ψ hφ hψ ha hc hφs hψs]
  simp only [PoincareGram.gramCoefficient,Int.cast_zero,
    NonquadraticZeroKloosterman.vanishes χ hχ,map_zero,zero_mul,Finset.sum_const_zero,
    ite_true,add_zero,PoincareGram.diagonalKernel]

/-- The original quotient inner product equals the explicit positive-height pairing. -/
theorem inner_eq (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (φ ψ : ℝ→ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Set.Icc a b) (hψs : Function.support ψ⊆Set.Icc c d) :
    inner ℂ (value χ 0 ψ hψ hc hψs) (value χ 0 φ hφ ha hφs)=
      ∫y in Set.Ioi (0:ℝ),φ y*conj (ψ y)/(y:ℂ)^2 := by
  rw [← gram_eq_inner]
  exact gram_eq χ hχ φ ψ hφ hψ ha hc hφs hψs

/-- Multiplying a vertical test by y gives exactly ordinary dy pairing, with no missing factor. -/
theorem normalized_inner (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (f g : ℝ→ℂ) (hf : Continuous f) (hg : Continuous g)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hfs : Function.support f⊆Set.Icc a b) (hgs : Function.support g⊆Set.Icc c d) :
    inner ℂ (value χ 0 (fun y => (y:ℂ)*g y) (Complex.continuous_ofReal.mul hg) hc
        ((Function.support_mul_subset_right _ _).trans hgs))
      (value χ 0 (fun y => (y:ℂ)*f y) (Complex.continuous_ofReal.mul hf) ha
        ((Function.support_mul_subset_right _ _).trans hfs))=
      ∫y in Set.Ioi (0:ℝ),f y*conj (g y) := by
  rw [inner_eq χ hχ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hn : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [map_mul,conj_ofReal]
  field_simp

/-- Actual normalized compact n=0 Poincare series preserve the full L² norm. -/
theorem normalized_norm_sq (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (f : ℝ→ℂ) (hf : Continuous f) {a b : ℝ} (ha : 0<a)
    (hfs : Function.support f⊆Set.Icc a b) :
    ‖value χ 0 (fun y => (y:ℂ)*f y) (Complex.continuous_ofReal.mul hf) ha
        ((Function.support_mul_subset_right _ _).trans hfs)‖^2=
      ∫y in Set.Ioi (0:ℝ),‖f y‖^2 := by
  have he := congrArg Complex.re (normalized_inner χ hχ f f hf hf ha ha hfs hfs)
  refine (norm_sq_eq_re_inner (𝕜:=ℂ) _).trans (he.trans ?_)
  have hi : IntegrableOn (fun y => f y*conj (f y)) (Set.Ioi (0:ℝ)) := by
    have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfs
    have hm : MemLp f 2 (volume.restrict (Set.Ioi (0:ℝ))) := hf.memLp_of_hasCompactSupport hs
    exact hm.integrable_mul hm.star
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with y
  rw [Complex.mul_conj',← Complex.ofReal_pow]
  rfl

end DirichletWeylBound.NonquadraticInfinityGram
