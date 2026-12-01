module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspThetaConnection
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringGammaNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspRowFunctionalEquation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspConnectionNormalization
open Classical Complex UpperHalfPlane AllCuspLogPackets AllCuspCellCode AllCuspFiniteRowKernel
open AllCuspThetaConnection AllCuspRegularizedSpan AllCuspFiniteCells AllCuspPrimitiveRows
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma denominator_arch (ψ : DirichletCharacter ℂ q) (s : ℂ) :
    BinaryPrimitiveContinuation.denominator q ψ s=arch q s*ψ.LFunction (2*s) := by
  unfold BinaryPrimitiveContinuation.denominator arch
  ring

lemma arch_ratio (s : ℂ) : arch q s/arch q (1-s)=
    (q:ℂ)^(2*s-1)*(Real.pi:ℂ)^(1-2*s)*Gamma s/Gamma (1-s) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hqe : (q:ℂ)^(2*s-1)=(q:ℂ)^s/(q:ℂ)^(1-s) := by
    rw [←Complex.cpow_sub _ _ hq]
    congr 1
    ring
  have hpe : (Real.pi:ℂ)^(1-2*s)=(Real.pi:ℂ)^(-s)/(Real.pi:ℂ)^(-(1-s)) := by
    rw [←Complex.cpow_sub _ _ hp]
    congr 1
    ring
  rw [hqe,hpe]
  unfold arch
  ring

lemma gamma_factor (s : ℂ) (hc : cos ((Real.pi:ℂ)*s)≠0) :
    (Real.sqrt Real.pi:ℂ)*Gamma ((1-s)-1/2)/Gamma (1-s)*
      FiniteRowFunctionalEquation.factor ⟨q,NeZero.pos q⟩ (1-s)=arch q s/arch q (1-s) := by
  rw [arch_ratio]
  unfold FiniteRowFunctionalEquation.factor
  simp only [PNat.mk_coe]
  rw [show 2-2*(1-s)=2*s by ring,show 1-2*(1-s)=2*s-1 by ring,
    show (1-s)-1/2=1/2-s by ring]
  calc
    _=(q:ℂ)^(2*s-1)/Gamma (1-s)*
      ((Real.sqrt Real.pi:ℂ)*Gamma (1/2-s)*(2*Real.pi:ℂ)^(-(2*s))*Gamma (2*s)*
        (exp (Real.pi*Complex.I*(2*s)/2)+exp (-Real.pi*Complex.I*(2*s)/2))) := by ring
    _=_ := by rw [ScatteringGammaNormalization.gamma_factor s hc];ring

lemma factor_ratio (i j : SingularCusp χ) (s : ℂ) :
    AllCuspNormalizedContinuation.factor χ j (1-s)/AllCuspNormalizedContinuation.factor χ i s*
      (width χ i:ℂ)=(width χ i:ℂ)^s*(width χ j:ℂ)^s := by
  have hi : (width χ i:ℂ)≠0 := by exact_mod_cast (width χ i).ne_zero
  have hj : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hip : (width χ i:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (.inl hi)
  unfold AllCuspNormalizedContinuation.factor
  rw [show -(1-s)=s-1 by ring,Complex.cpow_sub _ _ hj,Complex.cpow_one,Complex.cpow_neg]
  field_simp

lemma scale_power (i j : SingularCusp χ) (s : ℂ) :
    (scale χ i j:ℂ)^(-(2*(1-s)))*multiplicity χ i j=
      (width χ i:ℂ)^s*(width χ j:ℂ)^s/(q:ℂ)^2 := by
  have hi : (width χ i:ℂ)≠0 := by exact_mod_cast (width χ i).ne_zero
  have hj : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
  have hsq : (scale χ i j)^2=(width χ j:ℝ)*(width χ i:ℝ) := by
    simp only [scale,mul_pow,Real.sq_sqrt (show 0≤(width χ j:ℝ) by positivity),
      Real.sq_sqrt (show 0≤(width χ i:ℝ) by positivity)]
  have he : (scale χ i j:ℂ)^(-(2*(1-s)))=
      (((scale χ i j)^2:ℝ):ℂ)^(s-1) := by
    have h := Complex.cpow_mul_ofReal_nonneg (scale_pos χ i j).le 2 (s-1)
    simpa only [Complex.ofReal_ofNat,Real.rpow_two,show -(2*(1-s))=2*(s-1) by ring] using h
  rw [he,hsq,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (show 0≤(width χ j:ℝ) by positivity) (show 0≤(width χ i:ℝ) by positivity)]
  simp only [Complex.ofReal_natCast]
  rw [Complex.cpow_sub _ _ hj,Complex.cpow_sub _ _ hi,Complex.cpow_one,Complex.cpow_one]
  unfold AllCuspPrimitiveRows.multiplicity
  field_simp

lemma rawEntry_eq (i j : SingularCusp χ) (s : ℂ) : rawEntry χ i j s=
    (q:ℂ)⁻¹*arch q s*((width χ i:ℂ)/(q:ℂ))/arch q (1-s)*
      FiniteRowFunctionalEquation.transformed ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (1-s) := by
  unfold rawEntry FiniteRowFunctionalEquation.transformed
  simp only [denominator_arch,show 2-2*(1-s)=2*s by ring,div_eq_mul_inv,mul_inv,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [mul_assoc,mul_comm,mul_left_comm]
  rfl

lemma entry_eq (i j : SingularCusp χ) (s : ℂ) (hc : cos ((Real.pi:ℂ)*s)≠0) :
    entry χ i j s=AllCuspRowFunctionalEquation.transformed χ i j (1-s) := by
  rw [entry,rawEntry_eq]
  have hf := factor_ratio χ i j s
  have hg := gamma_factor (q:=q) s hc
  have hw := scale_power χ i j s
  unfold AllCuspRowFunctionalEquation.transformed
  calc
    _=((width χ i:ℂ)^s*(width χ j:ℂ)^s/(q:ℂ)^2)*(arch q s/arch q (1-s))*
      FiniteRowFunctionalEquation.transformed ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (1-s) := by
      rw [←hf]
      ring
    _=_ := by rw [←hw,←hg];ring

end DirichletWeylBound.AllCuspConnectionNormalization
