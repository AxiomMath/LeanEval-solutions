module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.MultidimensionalPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPeriodicTheta
open Complex UpperHalfPlane BinaryGaussianCoordinates BinaryGaussianFourier MultidimensionalPoisson
open scoped FourierTransform

variable (q : ℕ) [NeZero q]

/-- The genuine periodic binary theta series, with all integer pairs retained. -/
def theta (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (t : ℝ) : ℂ :=
  ∑' n : Fin 2→ℤ,A (residues 2 q n)*
    Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))

lemma theta_eq_gaussian (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    theta q A z t=∑' n : Fin 2→ℤ,A (residues 2 q n)*gaussian z t ht (latticePoint 2 1 n) := by
  simp only [theta,gaussian_apply]

lemma summable_theta (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    Summable (fun n : Fin 2→ℤ=>A (residues 2 q n)*
      Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))) := by
  simpa only [gaussian_apply] using summable_periodic 2 q (gaussian z t ht) A

/-- Exact finite positive Fourier factor at an arbitrary integral frequency pair. -/
def dualWeight (A : (Fin 2→Fin q)→ℂ) (m : Fin 2→ℤ) : ℂ :=
  ∑ a : Fin 2→Fin q,A a*Complex.exp
    (2*Real.pi*Complex.I*((∑ i,(m i:ℝ)*((a i).val:ℝ))/(q:ℝ)))

omit [NeZero q] in
lemma quadratic_lattice (z : ℍ) (a : ℝ) (m : Fin 2→ℤ) :
    quadratic z (rotate (latticePoint 2 a m))=
      a^2*quadratic z (rotate (latticePoint 2 1 m)) := by
  simp [quadratic,rotate,latticePoint]
  ring

omit [NeZero q] in
lemma fourier_lattice (z : ℍ) {t : ℝ} (ht : 0<t) (m : Fin 2→ℤ) :
    𝓕 (gaussian z t ht : Space→ℂ) (latticePoint 2 (q:ℝ)⁻¹ m)=
      (t:ℂ)⁻¹*Complex.exp (-((Real.pi/((q:ℝ)^2*t):ℝ):ℂ)*
        (quadratic z (rotate (latticePoint 2 1 m)):ℂ)) := by
  rw [gaussian_fourier,quadratic_lattice]
  congr 1
  congr 1
  push_cast
  field_simp

/-- Actual Poisson inversion for the full periodic theta series, before reindexing its rotation. -/
lemma theta_poisson (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    theta q A z t=((q:ℂ)^2*(t:ℂ))⁻¹*
      ∑' m : Fin 2→ℤ,Complex.exp (-((Real.pi/((q:ℝ)^2*t):ℝ):ℂ)*
        (quadratic z (rotate (latticePoint 2 1 m)):ℂ))*dualWeight q A m := by
  rw [theta_eq_gaussian q A z ht,periodic_poisson_exp]
  simp_rw [fourier_lattice q z ht]
  change (((q:ℝ)^2:ℝ):ℂ)⁻¹*(∑' m : Fin 2→ℤ,(t:ℂ)⁻¹*
    Complex.exp (-((Real.pi/((q:ℝ)^2*t):ℝ):ℂ)*(quadratic z (rotate (latticePoint 2 1 m)):ℂ))*
      dualWeight q A m)=_
  simp_rw [mul_assoc]
  rw [tsum_mul_left,←mul_assoc,Complex.ofReal_pow,mul_inv]
  simp only [Complex.ofReal_natCast]

end DirichletWeylBound.BinaryPeriodicTheta
