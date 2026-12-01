module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetKernel

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetTranslation
open UpperHalfPlane TernaryTraceZero TernaryThetaPolar TernaryThetaDual TernaryThetaDiscriminant
open TernaryThetaCosetArithmetic TernaryThetaCosetKernel TernaryThetaPartialDerivatives

/-- Standard additive phase, with the positive sign fixed explicitly. -/
def e (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

lemma e_add (x y : ℝ) : e (x+y)=e x*e y := by
  unfold e
  rw [show (((2*Real.pi*(x+y):ℝ):ℂ)*Complex.I)=
    (((2*Real.pi*x:ℝ):ℂ)*Complex.I)+(((2*Real.pi*y:ℝ):ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_add]

lemma e_int (m : ℤ) : e (m:ℝ)=1 := by
  unfold e
  rw [show (((2*Real.pi*(m:ℝ):ℝ):ℂ)*Complex.I)=(m:ℂ)*(2*Real.pi*Complex.I) by
    push_cast
    ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma e_eq_of_integral_sub {x y : ℝ} (h : ∃m : ℤ,x-y=(m:ℝ)) : e x=e y := by
  obtain ⟨m,hm⟩ := h
  rw [show x=y+(m:ℝ) by linarith,e_add,e_int,mul_one]

/-- T phase on the actual discriminant coset. -/
def tPhase (N : ℕ) (r : Residues N) : ℂ :=
  e (quadratic (realParameter N (representative N r)))

lemma tPhase_point (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3→ℤ) :
    e (quadratic (point N r w))=tPhase N r := by
  apply e_eq_of_integral_sub
  unfold point
  rw [quadratic_realParameter,quadratic_realParameter]
  refine ⟨representative N r 0*w 0+w 0^2+representative N r 1*w 2+
    representative N r 2*w 1+(N:ℤ)*w 1*w 2,?_⟩
  exact_mod_cast quadratic_shift N (representative N r) w

/-- The literal upper-half-plane translation τ↦τ+1. -/
def translate (τ : ℍ) : ℍ := ⟨(τ:ℂ)+1,by simpa using τ.im_pos⟩

@[simp] lemma translate_re (τ : ℍ) : (translate τ).re=τ.re+1 := by rfl
@[simp] lemma translate_im (τ : ℍ) : (translate τ).im=τ.im := by simp [translate]

lemma scalarTerm_translate (z : ℍ) (u v : ℝ) (w : Fin 3→ℝ) :
    scalarTerm z (u+1) v w=e (quadratic w)*scalarTerm z u v w := by
  unfold scalarTerm e uFactor
  rw [show (((2*Real.pi*quadratic w:ℝ):ℂ)*Complex.I)*((u+1:ℝ):ℂ)+vFactor z w*(v:ℂ)=
    (((2*Real.pi*quadratic w:ℝ):ℂ)*Complex.I)+
      ((((2*Real.pi*quadratic w:ℝ):ℂ)*Complex.I)*(u:ℂ)+vFactor z w*(v:ℂ)) by push_cast;ring,
    Complex.exp_add]

lemma term_translate (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) (w : Fin 3→ℤ) :
    term N r z (translate τ) w=tPhase N r*term N r z τ w := by
  unfold term
  rw [translate_re,translate_im,scalarTerm_translate,tPhase_point]

/-- Genuine convergent coset T-transformation, with the exact representative-independent phase. -/
lemma raw_translate (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    raw N r z (translate τ)=tPhase N r*raw N r z τ := by
  unfold raw
  simp_rw [term_translate]
  exact tsum_mul_left

lemma normalized_translate (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    normalized N r z (translate τ)=tPhase N r*normalized N r z τ := by
  rw [normalized,translate_im,raw_translate,normalized]
  ring

lemma tPhase_formula (N : ℕ) (r : Residues N) :
    tPhase N r=e ((representative N r 0:ℝ)^2/4+
      (representative N r 1:ℝ)*(representative N r 2:ℝ)/(N:ℝ)) := by
  unfold tPhase
  rw [quadratic_realParameter,quadratic_parameter]
  push_cast
  rfl

end DirichletWeylBound.TernaryThetaCosetTranslation
