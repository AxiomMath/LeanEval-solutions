module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialTotient

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Jet algebra for the Kloosterman Dirichlet modulus

Defines the modulus `X^2 (X+1)^2`, its jet properties at `0` and `-1`, the polynomial logarithmic derivative, and canonical residue representatives.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial Classical
noncomputable section
variable (K : Type*) [Field K]

/-- The two first-order neighborhoods used for the Kloosterman Dirichlet character. -/
def kloostermanDirichletModulus : K[X] := X^2*(X+1)^2

/-- The Dirichlet modulus is monic. -/
@[simp] theorem kloostermanDirichletModulus_monic : (kloostermanDirichletModulus K).Monic := by
  simpa only [kloostermanDirichletModulus,C_1] using
    (monic_X.pow 2).mul ((monic_X_add_C (1 : K)).pow 2)

/-- The Dirichlet modulus has degree four. -/
@[simp] theorem kloostermanDirichletModulus_natDegree : (kloostermanDirichletModulus K).natDegree=4 := by
  have hX : (X : K[X])≠0 := X_ne_zero
  have hX1 : (X+1 : K[X])≠0 := by simpa only [C_1] using (monic_X_add_C (1 : K)).ne_zero
  simp [kloostermanDirichletModulus,natDegree_mul (pow_ne_zero 2 hX) (pow_ne_zero 2 hX1),
    natDegree_pow,show (X+1 : K[X]).natDegree=1 by simpa only [C_1] using natDegree_X_add_C (1 : K)]

variable {K}

/-- The modulus and its derivative vanish at both distinguished points in every characteristic. -/
theorem kloostermanDirichletModulus_jets {z : K} (hz : z=0 ∨ z=-1) :
    (kloostermanDirichletModulus K).eval z=0 ∧
      (kloostermanDirichletModulus K).derivative.eval z=0 := by
  rcases hz with rfl | rfl <;>
    simp [kloostermanDirichletModulus,derivative_mul,derivative_pow]

/-- Congruence modulo a polynomial with a double zero preserves its first two evaluations. -/
theorem polynomial_eval_derivative_eq_of_dvd {M f g : K[X]} {z : K}
    (hM : M.eval z=0) (hM' : M.derivative.eval z=0) (hfg : M∣f-g) :
    f.eval z=g.eval z ∧ f.derivative.eval z=g.derivative.eval z := by
  obtain ⟨h,hh⟩ := hfg
  have he := congrArg (fun f : K[X] => f.eval z) hh
  have hd := congrArg (fun f : K[X] => f.derivative.eval z) hh
  simp only [eval_sub,eval_mul,hM,zero_mul] at he
  simp only [derivative_sub,derivative_mul,eval_sub,eval_add,eval_mul,hM,hM',zero_mul,add_zero] at hd
  exact ⟨sub_eq_zero.mp he,sub_eq_zero.mp hd⟩

/-- Linear coprimality is the nonvanishing of evaluation. -/
theorem isCoprime_X_sub_C_iff_eval_ne_zero (z : K) (f : K[X]) :
    IsCoprime (X-C z) f ↔ f.eval z≠0 := by
  constructor
  · intro hc hz
    have hd : X-C z∣f := dvd_iff_isRoot.mpr hz
    exact ((prime_X_sub_C z).irreducible.dvd_iff_not_isCoprime.mp hd) hc
  · intro hz
    apply ((prime_X_sub_C z).irreducible.isCoprime_or_dvd f).resolve_right
    intro hd
    exact hz (dvd_iff_isRoot.mp hd)

/-- The unit support is exactly nonvanishing at zero and minus one. -/
theorem isCoprime_kloostermanDirichletModulus_iff (f : K[X]) :
    IsCoprime (kloostermanDirichletModulus K) f ↔ f.eval 0≠0 ∧ f.eval (-1)≠0 := by
  rw [kloostermanDirichletModulus,IsCoprime.mul_left_iff,
    IsCoprime.pow_left_iff (by norm_num : 0<2),IsCoprime.pow_left_iff (by norm_num : 0<2)]
  have h0 := isCoprime_X_sub_C_iff_eval_ne_zero (0 : K) f
  have h1 := isCoprime_X_sub_C_iff_eval_ne_zero (-1 : K) f
  simpa only [C_0,sub_zero,C_neg,C_1,sub_neg_eq_add] using and_congr h0 h1

/-- The polynomial logarithmic derivative at a specified point. -/
def polynomialLogDerivative (z : K) (f : K[X]) : K := f.derivative.eval z/f.eval z

/-- Logarithmic derivatives add under products whenever both values are nonzero. -/
theorem polynomialLogDerivative_mul (z : K) (f g : K[X])
    (hf : f.eval z≠0) (hg : g.eval z≠0) :
    polynomialLogDerivative z (f*g)=polynomialLogDerivative z f+polynomialLogDerivative z g := by
  simp only [polynomialLogDerivative,derivative_mul,eval_add,eval_mul]
  field_simp [hf,hg]

/-- A polynomial representative used only through invariant first-order jets. -/
def kloostermanResidueRepresentative (r : AdjoinRoot (kloostermanDirichletModulus K)) : K[X] :=
  Classical.choose (AdjoinRoot.mk_surjective r)

/-- Reducing the chosen representative returns the residue class. -/
@[simp] theorem mk_kloostermanResidueRepresentative (r : AdjoinRoot (kloostermanDirichletModulus K)) :
    AdjoinRoot.mk (kloostermanDirichletModulus K) (kloostermanResidueRepresentative r)=r :=
  Classical.choose_spec (AdjoinRoot.mk_surjective r)

/-- The logarithmic first-order jet of a residue at either distinguished point. -/
def kloostermanLogDerivative (z : K) (r : AdjoinRoot (kloostermanDirichletModulus K)) : K :=
  polynomialLogDerivative z (kloostermanResidueRepresentative r)

/-- First-order jet invariance makes the representative choice invisible. -/
theorem kloostermanLogDerivative_mk {z : K} (hz : z=0 ∨ z=-1) (f : K[X]) :
    kloostermanLogDerivative z (AdjoinRoot.mk (kloostermanDirichletModulus K) f)=polynomialLogDerivative z f := by
  obtain ⟨hz0,hz1⟩ := kloostermanDirichletModulus_jets hz
  have hfg := AdjoinRoot.mk_eq_mk.mp (mk_kloostermanResidueRepresentative
    (AdjoinRoot.mk (kloostermanDirichletModulus K) f))
  obtain ⟨h0,h1⟩ := polynomial_eval_derivative_eq_of_dvd hz0 hz1 hfg
  simp only [kloostermanLogDerivative,polynomialLogDerivative,h0,h1]

/-- Quotient units have representatives nonvanishing at both jet points. -/
theorem kloostermanRepresentative_eval_ne_zero {r : AdjoinRoot (kloostermanDirichletModulus K)}
    (hr : IsUnit r) {z : K} (hz : z=0 ∨ z=-1) : (kloostermanResidueRepresentative r).eval z≠0 := by
  have hu : IsUnit (AdjoinRoot.mk (kloostermanDirichletModulus K) (kloostermanResidueRepresentative r)) := by simpa using hr
  have hc := (polynomial_quotient_mk_isUnit_iff_isCoprime _ _).mp hu
  have he := (isCoprime_kloostermanDirichletModulus_iff _).mp hc
  rcases hz with rfl | rfl
  · exact he.1
  · exact he.2

/-- Each logarithmic jet is additive on the quotient unit group. -/
theorem kloostermanLogDerivative_mul {z : K} (hz : z=0 ∨ z=-1)
    (r s : AdjoinRoot (kloostermanDirichletModulus K)) (hr : IsUnit r) (hs : IsUnit s) :
    kloostermanLogDerivative z (r*s)=kloostermanLogDerivative z r+kloostermanLogDerivative z s := by
  have hm : AdjoinRoot.mk (kloostermanDirichletModulus K)
      (kloostermanResidueRepresentative r*kloostermanResidueRepresentative s)=r*s := by simp
  rw [←hm,kloostermanLogDerivative_mk hz,polynomialLogDerivative_mul _ _ _
    (kloostermanRepresentative_eval_ne_zero hr hz) (kloostermanRepresentative_eval_ne_zero hs hz)]
  rfl

end
end ChowlaAndTwinPrimeOverFqT
