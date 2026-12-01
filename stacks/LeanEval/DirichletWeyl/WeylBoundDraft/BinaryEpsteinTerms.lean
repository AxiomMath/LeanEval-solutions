module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryLatticeGCD
public import Mathlib.NumberTheory.DirichletCharacter.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinTerms
open Complex UpperHalfPlane BinaryGaussianCoordinates BinaryEpsteinSummability MultidimensionalPoisson

variable (q : ℕ) [NeZero q]

def term (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) (n : Fin 2→ℤ) : ℂ :=
  A (residues 2 q n)/((quadratic z (latticePoint 2 1 n)/(q:ℝ):ℝ):ℂ)^s

lemma norm_term (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) (n : Fin 2→ℤ) :
    ‖term q A z s n‖=‖A (residues 2 q n)‖/(quadratic z (latticePoint 2 1 n)/(q:ℝ))^s.re := by
  unfold term
  rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_nonneg
    (div_nonneg (quadratic_nonneg z n) (Nat.cast_nonneg q)) (by linarith : s.re≠0)]

lemma summable_norm (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : Fin 2→ℤ=>‖term q A z s n‖) := by
  simp_rw [norm_term q A z hs]
  exact summable_normalized q A z hs

lemma zero_term (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠0) : term q A z s 0=0 := by
  simp [term,quadratic,latticePoint,Complex.zero_cpow hs]

lemma series_eq_nonzero (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠0) :
    BinaryEpsteinMellin.series q A z s=∑' n : BinaryLatticeGCD.Nonzero,term q A z s n.val := by
  symm
  apply tsum_subtype_eq_of_support_subset
  intro n hn
  change n≠0
  intro h
  subst n
  exact hn (zero_term q A z hs)

lemma quadratic_scale (z : ℍ) (k : ℕ+) (n : Fin 2→ℤ) :
    quadratic z (latticePoint 2 1 (fun i=>(k:ℤ)*n i))=(k:ℝ)^2*quadratic z (latticePoint 2 1 n) := by
  simp [quadratic,latticePoint]
  ring

/-- Exact positive-scale factor in the genuine weighted binary term. -/
lemma term_scale (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q)
    (hA : ∀ (k : ℕ+) (n : Fin 2→ℤ),A (residues 2 q (fun i=>(k:ℤ)*n i))=
      ψ (k:ZMod q)*A (residues 2 q n))
    (z : ℍ) (s : ℂ) (k : ℕ+) (n : Fin 2→ℤ) :
    term q A z s (fun i=>(k:ℤ)*n i)=
      (ψ (k:ZMod q)*(k:ℂ)^(-(2*s)))*term q A z s n := by
  unfold term
  rw [hA,quadratic_scale,mul_div_assoc ((k:ℝ)^2),Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (div_nonneg (quadratic_nonneg z n) (Nat.cast_nonneg q)),
    Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [←Complex.natCast_cpow_natCast_mul (k:ℕ) 2 s]
  simp only [Nat.cast_ofNat,Complex.cpow_neg]
  ring

end DirichletWeylBound.BinaryEpsteinTerms
