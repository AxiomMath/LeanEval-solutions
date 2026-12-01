module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryFiniteFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinFunctionalEquation
open Complex UpperHalfPlane MeasureTheory Set
open BinaryThetaInversion BinaryThetaDecay BinaryThetaFEPair BinaryEpsteinContinuation

variable (q : ℕ) [NeZero q]

lemma zeroTerm_transform_twice (A : (Fin 2→Fin q)→ℂ) :
    zeroTerm q (transform q (transform q A))=(q:ℂ)^2*zeroTerm q A := by
  rw [BinaryFiniteFourier.transform_twice]
  rfl

lemma modified_dual_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) :
    (pair q A z).symm.f_modif=(pair q (transform q A) z).f_modif := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  unfold WeakFEPair.f_modif
  congr 1
  funext x
  simp only [WeakFEPair.symm_f,WeakFEPair.symm_g₀,WeakFEPair.symm_ε,
    WeakFEPair.symm_k,pair,inv_inv,smul_eq_mul,zeroTerm_transform_twice]
  congr 2
  field_simp
  funext y
  ring

/-- The genuine symmetrized Mellin continuation is exactly the continuation of the finite transform. -/
lemma dualCompleted_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    dualCompleted q A z s=completed q (transform q A) z s := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  unfold dualCompleted completed WeakFEPair.Λ WeakFEPair.Λ₀
  rw [modified_dual_eq]
  simp only [WeakFEPair.symm_f₀,WeakFEPair.symm_g₀,WeakFEPair.symm_ε,WeakFEPair.symm_k,
    pair,inv_inv,smul_eq_mul,zeroTerm_transform_twice]
  congr 1
  field_simp

/-- The actual finite-vector Epstein functional equation, including every residue coordinate. -/
lemma functional_equation (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) :
    completed q A z (1-s)=(q:ℂ)⁻¹*completed q (transform q A) z s := by
  rw [BinaryEpsteinContinuation.functional_equation,dualCompleted_eq]

end DirichletWeylBound.BinaryEpsteinFunctionalEquation
