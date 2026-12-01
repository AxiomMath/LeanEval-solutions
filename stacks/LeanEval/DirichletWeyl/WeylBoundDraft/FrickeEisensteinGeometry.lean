module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeGamma0

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinGeometry
open Complex PoincareSeries KloostermanCosets CongruenceSubgroup Matrix UpperHalfPlane
open NonholomorphicEisenstein
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma weight (χ : DirichletCharacter ℂ q) (g : Gamma0 q) (d : ℤ) (hd : g.val 1 1=d) :
    (nebentypus (χ⁻¹) g)⁻¹ = ((χ⁻¹)^2) (d:ZMod q) := by
  simp [nebentypus_apply,hd,MulChar.pow_apply',MulChar.inv_apply_eq_inv',inv_pow]

lemma determinant (g : Gamma0 q) :
    (((g.val : GL (Fin 2) ℝ)*FrickeMatrix.W q).det.val)=(q:ℝ) := by
  simp [map_mul,FrickeMatrix.W]

lemma denominator (g : Gamma0 q) (c d : ℤ) (hc : g.val 1 0= -((q:ℤ)*c))
    (hd : g.val 1 1=d) (z : UpperHalfPlane) :
    UpperHalfPlane.denom ((g.val : GL (Fin 2) ℝ)*FrickeMatrix.W q) z =
      (q:ℂ)*((d:ℂ)*z+(c:ℂ)) := by
  simp [UpperHalfPlane.denom,FrickeMatrix.W,Matrix.mul_apply,Fin.sum_univ_two,hc,hd]
  ring

/-- Exact Fricke height for the original row (-q*c,d). -/
lemma height (g : Gamma0 q) (c d : ℤ) (hc : g.val 1 0= -((q:ℤ)*c))
    (hd : g.val 1 1=d) (z : UpperHalfPlane) :
    (g.val • (FrickeMatrix.W q • z)).im = z.im/((q:ℝ)*Complex.normSq ((d:ℂ)*z+(c:ℂ))) := by
  change ((g.val : GL (Fin 2) ℝ) • (FrickeMatrix.W q • z)).im = _
  rw [←mul_smul,UpperHalfPlane.im_smul_eq_div_normSq,determinant,denominator g c d hc hd,
    map_mul,Complex.normSq_natCast,abs_of_nonneg (Nat.cast_nonneg q)]
  have hq : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

/-- Genuine scale factor in the height power; it is q^(-s), not q^(-2*s). -/
lemma height_power (g : Gamma0 q) (c d : ℤ) (hc : g.val 1 0= -((q:ℤ)*c))
    (hd : g.val 1 1=d) (z : UpperHalfPlane) (s : ℂ) :
    (((g.val • (FrickeMatrix.W q • z)).im:ℝ):ℂ)^s =
      (q:ℂ)^(-s)*((z.im/Complex.normSq ((d:ℂ)*z+(c:ℂ)):ℝ):ℂ)^s := by
  rw [height g c d hc hd]
  have he : z.im/((q:ℝ)*Complex.normSq ((d:ℂ)*z+(c:ℂ))) =
      (1/(q:ℝ))*(z.im/Complex.normSq ((d:ℂ)*z+(c:ℂ))) := by ring
  rw [he,ofReal_mul,mul_cpow_ofReal_nonneg (by positivity)
    (div_nonneg z.im_pos.le (Complex.normSq_nonneg _)),one_div,ofReal_inv,
    inv_cpow_ofReal_nonneg (Nat.cast_nonneg q),←cpow_neg,ofReal_natCast]

/-- Exact actual row summand after the original Fricke action. -/
lemma matrixTerm (χ : DirichletCharacter ℂ q) (g : Gamma0 q) (c d : ℤ)
    (hc : g.val 1 0= -((q:ℤ)*c)) (hd : g.val 1 1=d) (z : UpperHalfPlane) (s : ℂ) :
    PoincareSeries.matrixTerm (χ⁻¹) 0 (heightPower s) g (FrickeMatrix.W q • z) =
      (q:ℂ)^(-s)*((χ⁻¹)^2) (d:ZMod q)*
        ((z.im/Complex.normSq ((d:ℂ)*z+(c:ℂ)):ℝ):ℂ)^s := by
  simp only [PoincareSeries.matrixTerm,seed,heightPower,Int.cast_zero,zero_mul,
    Complex.exp_zero,one_mul]
  rw [weight χ g d hd,height_power g c d hc hd]
  ring

end DirichletWeylBound.FrickeEisensteinGeometry
