module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorBounds
open UpperHalfPlane Set TernaryThetaOddDiscriminant TernaryThetaOddCosetArithmetic
open TernaryThetaOddVectorKernel TernaryThetaOddSchwartz TernaryThetaMajorant
open TernaryThetaPartialDerivatives

lemma negative_sq_le (z : ℍ) (w : Fin 3→ℝ) : (negative z w)^2≤4*majorant z w := by
  unfold negative negativeBase majorant base
  nlinarith [sq_nonneg ((TernaryTraceZero.conjugate z.toSL2R⁻¹ w) 0),
    sq_nonneg ((TernaryTraceZero.conjugate z.toSL2R⁻¹ w) 1+
      (TernaryTraceZero.conjugate z.toSL2R⁻¹ w) 2)]

lemma negative_bound {C : ℝ} (hC : 0≤C) (z : ℍ) (w : Fin 3→ℝ)
    (h : majorant z w≤C*‖w‖^2) : |negative z w|≤2*Real.sqrt C*‖w‖ := by
  have hh := negative_sq_le z w
  have hs := Real.sq_sqrt hC
  have hn := norm_nonneg w
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*Real.sqrt C*‖w‖)).mp
  rw [sq_abs,mul_pow,mul_pow,hs]
  linarith

/-- The actual auxiliary lattice is an injectively indexed sublattice of the original level lattice. -/
def inflate (w : Fin 3→ℤ) : Fin 3→ℤ := ![3*w 0,w 1,w 2]

lemma inflate_injective : Function.Injective inflate := by
  intro v w h
  funext i
  fin_cases i
  · have h0 := congrFun h 0
    change 3*v 0=3*w 0 at h0
    exact mul_left_cancel₀ (by norm_num : (3:ℤ)≠0) h0
  · exact congrFun h 1
  · exact congrFun h 2

lemma summable_point_gaussian (N : ℕ) [NeZero N] (r : Residues N)
    {a : ℝ} (ha : 0<a) : Summable (fun w=>Real.exp (-a*‖point N r w‖^2)) := by
  have h := (TernaryThetaShiftedGaussian.summable_gaussian N
    (realParameter N (representative N r)) ha).comp_injective inflate_injective
  refine h.congr fun w => ?_
  rw [point_eq_shift]
  simp [Function.comp_apply,inflate,TernaryThetaPolar.embed,TernaryGaussianLattice.real]

lemma summable_point_polynomial (N : ℕ) [NeZero N] (r : Residues N)
    {a : ℝ} (ha : 0<a) (k : ℕ) :
    Summable (fun w=>(1+‖point N r w‖)^k*Real.exp (-a*‖point N r w‖^2)) := by
  obtain ⟨C,hC,h⟩ := TernaryThetaSchwartz.gaussian_weight_bound (show 0<a/2 by positivity) k
  apply ((summable_point_gaussian N r (show 0<a/2 by positivity)).mul_left C).of_nonneg_of_le
    (fun _=>by positivity)
  intro w
  have h' := h ‖point N r w‖
  rw [abs_of_nonneg (norm_nonneg _)] at h'
  calc
    _=((1+‖point N r w‖)^k*Real.exp (-(a/2)*‖point N r w‖^2))*
      Real.exp (-(a/2)*‖point N r w‖^2) := by
        rw [mul_assoc,←Real.exp_add]
        congr 2
        ring
    _≤_ := mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le

lemma norm_term (N : ℕ) (r : Residues N) (z τ : ℍ) (w : Fin 3→ℤ) :
    ‖term N r z τ w‖=|negative z (point N r w)| *
      Real.exp (-(2*Real.pi*τ.im)*majorant z (point N r w)) := by
  rw [term,test_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  congr 1
  simp [scalarTerm,uFactor,vFactor,Complex.norm_exp]
  ring

lemma uniform_bound (N : ℕ) [NeZero N] (r : Residues N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀w,‖term N r z τ w‖≤b w := by
  obtain ⟨c,hc,hcl⟩ := TernaryThetaCoercivity.compact_lower hK
  obtain ⟨C,hC,hCu⟩ := TernaryThetaCoercivity.compact_upper hK
  let a := 2*Real.pi*δ*c
  let D := 2*Real.sqrt C
  have ha : 0<a := by dsimp [a];positivity
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨(fun w=>D*((1+‖point N r w‖)^1*Real.exp (-a*‖point N r w‖^2))),
    (summable_point_polynomial N r ha 1).mul_left D,?_⟩
  intro z hz τ hτ w
  have hn : |negative z (point N r w)|≤D*(1+‖point N r w‖) :=
    (negative_bound hC.le z _ (hCu z hz _)).trans (by dsimp only [D] at hD ⊢;nlinarith)
  have hg : Real.exp (-(2*Real.pi*τ.im)*majorant z (point N r w))≤
      Real.exp (-a*‖point N r w‖^2) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hcl z hz (point N r w))
      (show 0≤2*Real.pi*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ (show 0≤2*Real.pi by positivity)) (nonneg z (point N r w))
    dsimp [a]
    nlinarith
  simp only [norm_term,pow_one,←mul_assoc]
  exact mul_le_mul hn hg (Real.exp_pos _).le (mul_nonneg hD (by positivity))

end DirichletWeylBound.TernaryThetaOddVectorBounds
