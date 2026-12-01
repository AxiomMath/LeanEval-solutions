module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularVectorBounds
open UpperHalfPlane Set TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaOddSchwartz TernaryThetaMajorant
open TernaryThetaPartialDerivatives
open TernaryThetaOddVectorBounds (negative_bound)

/-- The actual rectangular lattice is an injectively indexed sublattice of the original level lattice. -/
def inflate (M : ℕ) (w : Fin 3→ℤ) : Fin 3→ℤ := ![(M:ℤ)*w 0,w 1,w 2]

lemma inflate_injective (M : ℕ) [NeZero M] : Function.Injective (inflate M) := by
  intro v w h
  funext i
  fin_cases i
  · have h0 := congrFun h 0
    change (M:ℤ)*v 0=(M:ℤ)*w 0 at h0
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne M : (M:ℤ)≠0) h0
  · exact congrFun h 1
  · exact congrFun h 2

lemma summable_point_gaussian (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N)
    {a : ℝ} (ha : 0<a) : Summable (fun w=>Real.exp (-a*‖point M N r w‖^2)) := by
  have h := (TernaryThetaShiftedGaussian.summable_gaussian N
    (realParameter M N (representative M N r)) ha).comp_injective (inflate_injective M)
  refine h.congr fun w => ?_
  rw [point_eq_shift]
  simp [Function.comp_apply,inflate,TernaryThetaPolar.embed,TernaryGaussianLattice.real]

lemma summable_point_polynomial (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N)
    {a : ℝ} (ha : 0<a) (k : ℕ) :
    Summable (fun w=>(1+‖point M N r w‖)^k*Real.exp (-a*‖point M N r w‖^2)) := by
  obtain ⟨C,hC,h⟩ := TernaryThetaSchwartz.gaussian_weight_bound (show 0<a/2 by positivity) k
  apply ((summable_point_gaussian M N r (show 0<a/2 by positivity)).mul_left C).of_nonneg_of_le
    (fun _=>by positivity)
  intro w
  have h' := h ‖point M N r w‖
  rw [abs_of_nonneg (norm_nonneg _)] at h'
  calc
    _=((1+‖point M N r w‖)^k*Real.exp (-(a/2)*‖point M N r w‖^2))*
      Real.exp (-(a/2)*‖point M N r w‖^2) := by
        rw [mul_assoc,←Real.exp_add]
        congr 2
        ring
    _≤_ := mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le

lemma norm_term (M N : ℕ) (r : Residues M N) (z τ : ℍ) (w : Fin 3→ℤ) :
    ‖term M N r z τ w‖=|negative z (point M N r w)| *
      Real.exp (-(2*Real.pi*τ.im)*majorant z (point M N r w)) := by
  rw [term,test_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  congr 1
  simp [scalarTerm,uFactor,vFactor,Complex.norm_exp]
  ring

lemma uniform_bound (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀w,‖term M N r z τ w‖≤b w := by
  obtain ⟨c,hc,hcl⟩ := TernaryThetaCoercivity.compact_lower hK
  obtain ⟨C,hC,hCu⟩ := TernaryThetaCoercivity.compact_upper hK
  let a := 2*Real.pi*δ*c
  let D := 2*Real.sqrt C
  have ha : 0<a := by dsimp [a];positivity
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨(fun w=>D*((1+‖point M N r w‖)^1*Real.exp (-a*‖point M N r w‖^2))),
    (summable_point_polynomial M N r ha 1).mul_left D,?_⟩
  intro z hz τ hτ w
  have hn : |negative z (point M N r w)|≤D*(1+‖point M N r w‖) :=
    (negative_bound hC.le z _ (hCu z hz _)).trans (by dsimp only [D] at hD ⊢;nlinarith)
  have hg : Real.exp (-(2*Real.pi*τ.im)*majorant z (point M N r w))≤
      Real.exp (-a*‖point M N r w‖^2) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hcl z hz (point M N r w))
      (show 0≤2*Real.pi*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ (show 0≤2*Real.pi by positivity)) (nonneg z (point M N r w))
    dsimp [a]
    nlinarith
  simp only [norm_term,pow_one,←mul_assoc]
  exact mul_le_mul hn hg (Real.exp_pos _).le (mul_nonneg hD (by positivity))

end DirichletWeylBound.TernaryThetaRectangularVectorBounds
