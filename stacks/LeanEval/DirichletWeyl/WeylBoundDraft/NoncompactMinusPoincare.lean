module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOppositeModulusLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NoncompactMinusPoincare
open Complex MeasureTheory Set

/-- Pure normalization for the literal opposite kernel, preserving the signed Gram coefficient. -/
lemma coefficient {a C : ℝ} (ha : 0<a) (hC : 0<C) (z w : ℂ) :
    z*((a:ℂ)⁻¹*((2*((a/C:ℝ):ℂ)/(Real.pi:ℂ))*w))=
      2*z/((Real.pi:ℂ)*(C:ℂ))*w := by
  have hac := Complex.ofReal_ne_zero.mpr ha.ne'
  have hCc := Complex.ofReal_ne_zero.mpr hC.ne'
  rw [Complex.ofReal_div]
  field_simp

/-- The actual mixed signed term follows from any established literal Minus identity. -/
theorem term_eq (φ ψ : ℝ→ℂ) (g : ℝ→ℂ)
    (hU : ∀X : ℝ,0<X → CommonSeedMinusKernel.value φ ψ X=
      (2*(X:ℂ)/(Real.pi:ℂ))*g (4*Real.pi*X))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ)
    (hn : 0<n) (hm : 0<m) (r : ℕ+) :
    OriginalOppositeModulusLimit.term χ n m φ ψ r=
      2*PoincareGram.gramCoefficient χ (n:ℤ) (-(m:ℤ)) r/
        ((Real.pi:ℂ)*((q*r.val:ℕ):ℂ))*g
          (4*Real.pi*Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ)) := by
  have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) r.property
  have hs : 0<Real.sqrt ((n:ℝ)*m) := Real.sqrt_pos.mpr
    (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))
  rw [OriginalOppositeModulusLimit.term,CommonSeedMinusKernelScaling.integral_scale n m hn hm _ _ hc,
    hU _ (div_pos hs hc)]
  simpa only [mul_div_assoc,Complex.ofReal_natCast] using
    coefficient hs hc (PoincareGram.gramCoefficient χ (n:ℤ) (-(m:ℤ)) r)
      (g (4*Real.pi*(Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ))))

theorem gram_eq (φ ψ : ℝ→ℂ) (g : ℝ→ℂ)
    (hU : ∀X : ℝ,0<X → CommonSeedMinusKernel.value φ ψ X=
      (2*(X:ℂ)/(Real.pi:ℂ))*g (4*Real.pi*X))
    (n m : ℕ) (hn : 0<n) (hm : 0<m) {C : ℝ} (hC : 0<C) :
    (∫y in Ioi (0:ℝ),∫v : ℝ,PoincareGram.gramKernel (n:ℤ) (-(m:ℤ))
      (PoincareBesselScaling.seed n φ) (PoincareBesselScaling.seed m ψ) C y v)=
      (2/((Real.pi:ℂ)*(C:ℂ)))*g (4*Real.pi*Real.sqrt ((n:ℝ)*m)/C) := by
  have hs : 0<Real.sqrt ((n:ℝ)*m) := Real.sqrt_pos.mpr
    (mul_pos (by exact_mod_cast hn) (by exact_mod_cast hm))
  rw [CommonSeedMinusKernelScaling.integral_scale n m hn hm _ _ hC,hU _ (div_pos hs hC)]
  simpa only [one_mul,mul_one,mul_div_assoc] using coefficient hs hC 1
    (g (4*Real.pi*(Real.sqrt ((n:ℝ)*m)/C)))

end DirichletWeylBound.NoncompactMinusPoincare
