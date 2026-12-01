module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedHDual
public import Mathlib.Analysis.Complex.CauchyIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinDualHolomorphy

open Complex ProductMellin MellinHolomorphy

variable {q : ℕ} [NeZero q]

/-- The actual Mellin coefficient times the signed nonprincipal H expression is holomorphic
in each shifted coordinate throughout Re(s_i)>1/2. No character-sum bound is needed. -/
theorem differentiableAt_nonprincipal_product (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : Continuous f) (ha : ∀ j, 0 < a j)
    (hsupp : Function.support f ⊆ box a b) (s : Fin 4 → ℂ) (i : Fin 4) (z : ℂ)
    (hs : ∀ j, 1/2 < (Function.update s i z j).re) :
    DifferentiableAt ℂ (fun z => mellin f (Function.update s i z)*
      SignedHDual.nonprincipal χ w (Function.update s i z)) z := by
  have hpath : Differentiable ℂ (fun z : ℂ => Function.update s i z) := by
    apply differentiable_pi.mpr
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Function.update,hji]
  exact (differentiable_mellin_update hf ha hsupp s i z).mul
    ((SignedHDual.differentiableAt_nonprincipal hq χ hχ w _ hs).comp z (hpath z))

/-- The genuine principal product is holomorphic off its four explicit coordinate poles. -/
theorem differentiableAt_principal_product (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : Continuous f) (ha : ∀ j, 0 < a j)
    (hsupp : Function.support f ⊆ box a b) (s : Fin 4 → ℂ) (i : Fin 4) (z : ℂ)
    (hs : ∀ j, 1/2 < (Function.update s i z j).re)
    (hpole : ∀ j, Function.update s i z j ≠ 1) :
    DifferentiableAt ℂ (fun z => mellin f (Function.update s i z)*
      DualAllPrimes.principal χ (Function.update s i z)) z := by
  have hpath : Differentiable ℂ (fun z : ℂ => Function.update s i z) := by
    apply differentiable_pi.mpr
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Function.update,hji]
  exact (differentiable_mellin_update hf ha hsupp s i z).mul
    ((DualAllPrimes.differentiableAt_principal hq χ hχ _ hs hpole).comp z (hpath z))

/-- Finite Cauchy rectangle for the actual signed nonprincipal Mellin integrand. The
only remaining input for an infinite contour shift is control of its horizontal limits. -/
theorem nonprincipal_rectangle (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ)
    {f : Space 4 → ℂ} {a b : Fin 4 → ℝ} (hf : Continuous f) (ha : ∀ j, 0 < a j)
    (hsupp : Function.support f ⊆ box a b) (s : Fin 4 → ℂ) (i : Fin 4)
    (hs : ∀ j, j ≠ i → 1/2 < (s j).re) (u v T : ℝ) (hu : 1/2 < u) (hv : 1/2 < v) :
    let F := fun z : ℂ => mellin f (Function.update s i z)*SignedHDual.nonprincipal χ w (Function.update s i z)
    (∫ x in u..v, F ((x:ℂ)+(-T:ℝ)*I)) - (∫ x in u..v, F ((x:ℂ)+(T:ℂ)*I)) +
      I*(∫ t in -T..T, F ((v:ℂ)+(t:ℂ)*I)) - I*(∫ t in -T..T, F ((u:ℂ)+(t:ℂ)*I)) = 0 := by
  intro F
  have hF : DifferentiableOn ℂ F {z | z.re ∈ Set.uIcc u v} := by
    intro z hz
    apply (differentiableAt_nonprincipal_product hq χ hχ w hf ha hsupp s i z ?_).differentiableWithinAt
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      exact (lt_min hu hv).trans_le hz.1
    · simpa [Function.update,hji] using hs j hji
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((u:ℂ)+(-T:ℝ)*I) ((v:ℂ)+(T:ℂ)*I) (hF.mono ?_)
  · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
      Complex.mul_im,mul_one,zero_add,Complex.zero_re,Complex.zero_im,smul_eq_mul] using h
  · intro z hz
    simpa using hz.1

end DirichletWeylBound.MellinDualHolomorphy
