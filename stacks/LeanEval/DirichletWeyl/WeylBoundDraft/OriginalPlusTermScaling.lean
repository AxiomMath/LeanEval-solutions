module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedPlusNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGramModulusLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPlusTermScaling
open Complex

/-- Generic passage from an actual common-seed kernel identity to the literal original
positive-index modulus term. The ordered Gram coefficient is unchanged. -/
theorem term_eq (φ ψ : ℝ→ℂ) (g : ℝ→ℂ)
    (hU : ∀X : ℝ,0<X → CommonSeedUniversalKernel.value φ ψ X=
      ((X:ℂ)/(Real.pi:ℂ))*g (4*Real.pi*X))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ)
    (hn : 0<n) (hm : 0<m) (r : ℕ+) :
    OriginalGramModulusLimit.term χ n m φ ψ r=
      PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r/
        ((Real.pi:ℂ)*((q*r.val:ℕ):ℂ))*g
          (4*Real.pi*Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ)) := by
  have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
  have hs : 0<Real.sqrt ((n:ℝ)*m) := Real.sqrt_pos.mpr
    (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))
  rw [OriginalGramModulusLimit.term,CommonSeedKernelScaling.integral_scale n m hn hm _ _ hc,
    hU _ (div_pos hs hc)]
  simpa only [mul_div_assoc,Complex.ofReal_natCast] using
    CommonSeedPlusNormalization.coefficient hs hc
      (PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r)
      (g (4*Real.pi*(Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ))))

end DirichletWeylBound.OriginalPlusTermScaling
