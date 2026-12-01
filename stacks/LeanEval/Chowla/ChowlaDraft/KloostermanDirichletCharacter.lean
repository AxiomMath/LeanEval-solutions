module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KloostermanDirichletJets

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Dirichlet character attached to Kloosterman sums

Constructs the additive phase on first-order jets at `0` and `-1`, and the resulting Dirichlet character `kloostermanDirichletChar` modulo `X^2 (X+1)^2`, with jet witnesses realizing prescribed phases.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The additive phase of the two logarithmic first-order jets. -/
def kloostermanResiduePhase (a b : K) (r : AdjoinRoot (kloostermanDirichletModulus K)) : K :=
  -a * kloostermanLogDerivative 0 r + b * kloostermanLogDerivative (-1) r

/-- The phase of a residue class is computed from any representative polynomial. -/
@[simp] theorem kloostermanResiduePhase_mk (a b : K) (f : K[X]) :
    kloostermanResiduePhase a b (AdjoinRoot.mk (kloostermanDirichletModulus K) f) =
      -a * f.derivative.eval 0 / f.eval 0 + b * f.derivative.eval (-1) / f.eval (-1) := by
  simp only [kloostermanResiduePhase,kloostermanLogDerivative_mk (Or.inl rfl),
    kloostermanLogDerivative_mk (Or.inr rfl),polynomialLogDerivative]
  ring

/-- The phase of the class of `1` is zero. -/
@[simp] theorem kloostermanResiduePhase_one (a b : K) :
    kloostermanResiduePhase a b 1=0 := by
  have h := kloostermanResiduePhase_mk a b (1 : K[X])
  simpa using h

/-- The phase is additive on products of quotient units. -/
theorem kloostermanResiduePhase_mul (a b : K)
    (r s : AdjoinRoot (kloostermanDirichletModulus K)) (hr : IsUnit r) (hs : IsUnit s) :
    kloostermanResiduePhase a b (r*s)=kloostermanResiduePhase a b r+kloostermanResiduePhase a b s := by
  simp only [kloostermanResiduePhase,
    kloostermanLogDerivative_mul (Or.inl rfl) r s hr hs,
    kloostermanLogDerivative_mul (Or.inr rfl) r s hr hs]
  ring

/-- The quotient character underlying the Kloosterman degree-four Dirichlet polynomial. -/
def kloostermanDirichletChar (ψ : AddChar K ℂ) (a b : K) :
    MulChar (AdjoinRoot (kloostermanDirichletModulus K)) ℂ :=
  MulChar.ofUnitHom (MonoidHom.toHomUnits
    { toFun := fun u => ψ (kloostermanResiduePhase a b (u : AdjoinRoot (kloostermanDirichletModulus K)))
      map_one' := by simp
      map_mul' := fun u v => by
        rw [Units.val_mul,kloostermanResiduePhase_mul a b _ _ u.isUnit v.isUnit,ψ.map_add_eq_mul] })

/-- On units the character is the additive character of the logarithmic phase. -/
theorem kloostermanDirichletChar_apply_unit (ψ : AddChar K ℂ) (a b : K)
    {r : AdjoinRoot (kloostermanDirichletModulus K)} (hr : IsUnit r) :
    kloostermanDirichletChar ψ a b r=ψ (kloostermanResiduePhase a b r) := by
  rcases hr with ⟨u,rfl⟩
  simp [kloostermanDirichletChar]

/-- The character has the required logarithmic derivative formula on coprime polynomials. -/
theorem kloostermanDirichletChar_mk_of_coprime (ψ : AddChar K ℂ) (a b : K) (f : K[X])
    (hf : IsCoprime (kloostermanDirichletModulus K) f) :
    kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) f)=
      ψ (-a*f.derivative.eval 0/f.eval 0+b*f.derivative.eval (-1)/f.eval (-1)) := by
  have hu : IsUnit (AdjoinRoot.mk (kloostermanDirichletModulus K) f) :=
    (polynomial_quotient_mk_isUnit_iff_isCoprime _ _).mpr hf
  rw [kloostermanDirichletChar_apply_unit ψ a b hu,kloostermanResiduePhase_mk]

/-- Away from the unit support the quotient character vanishes. -/
theorem kloostermanDirichletChar_mk_of_not_coprime (ψ : AddChar K ℂ) (a b : K) (f : K[X])
    (hf : ¬IsCoprime (kloostermanDirichletModulus K) f) :
    kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) f)=0 :=
  (kloostermanDirichletChar ψ a b).map_nonunit
    (fun h => hf ((polynomial_quotient_mk_isUnit_iff_isCoprime _ _).mp h))

/-- An explicit simultaneous first-order jet witness, valid in every characteristic. -/
def kloostermanJetWitness (d₀ d₁ : K) : K[X] :=
  1+C d₀*X*(X+1)^2+C d₁*X^2*(X+1)

/-- The jet witness has value determined by `d₀` at `0`. -/
@[simp] theorem kloostermanJetWitness_eval_zero (d₀ d₁ : K) :
    (kloostermanJetWitness d₀ d₁).eval 0=1 := by simp [kloostermanJetWitness]

/-- The jet witness has value determined by `d₀` at `-1`. -/
@[simp] theorem kloostermanJetWitness_eval_neg_one (d₀ d₁ : K) :
    (kloostermanJetWitness d₀ d₁).eval (-1)=1 := by simp [kloostermanJetWitness]

/-- The derivative of the jet witness at `0` is determined by `d₁`. -/
@[simp] theorem kloostermanJetWitness_derivative_eval_zero (d₀ d₁ : K) :
    (kloostermanJetWitness d₀ d₁).derivative.eval 0=d₀ := by
  simp [kloostermanJetWitness,derivative_mul,derivative_pow]

/-- The derivative of the jet witness at `-1` is determined by `d₁`. -/
@[simp] theorem kloostermanJetWitness_derivative_eval_neg_one (d₀ d₁ : K) :
    (kloostermanJetWitness d₀ d₁).derivative.eval (-1)=d₁ := by
  simp [kloostermanJetWitness,derivative_mul,derivative_pow]

/-- Every jet witness is coprime to the degree-four modulus. -/
theorem kloostermanJetWitness_coprime (d₀ d₁ : K) :
    IsCoprime (kloostermanDirichletModulus K) (kloostermanJetWitness d₀ d₁) := by
  simp [isCoprime_kloostermanDirichletModulus_iff]

/-- The Dirichlet character at the jet witness is the additive character of the prescribed phase. -/
@[simp] theorem kloostermanDirichletChar_jetWitness (ψ : AddChar K ℂ) (a b d₀ d₁ : K) :
    kloostermanDirichletChar ψ a b
      (AdjoinRoot.mk (kloostermanDirichletModulus K) (kloostermanJetWitness d₀ d₁))=
      ψ (-a*d₀+b*d₁) := by
  rw [kloostermanDirichletChar_mk_of_coprime ψ a b _ (kloostermanJetWitness_coprime _ _)]
  simp

/-- A nonzero first coefficient makes this character nonprincipal for every nontrivial ψ. -/
theorem kloostermanDirichletChar_ne_one (ψ : AddChar K ℂ) (hψ : ψ≠0) (a b : K) (ha : a≠0) :
    kloostermanDirichletChar ψ a b≠1 := by
  intro hχ
  apply hψ
  ext y
  have hu : IsUnit (AdjoinRoot.mk (kloostermanDirichletModulus K)
      (kloostermanJetWitness (-(a⁻¹*y)) (0 : K))) :=
    (polynomial_quotient_mk_isUnit_iff_isCoprime _ _).mpr
      (kloostermanJetWitness_coprime (-(a⁻¹*y)) (0 : K))
  have h := kloostermanDirichletChar_jetWitness ψ a b (-(a⁻¹*y)) 0
  rw [hχ,MulChar.one_apply hu] at h
  have hy : -a * -(a⁻¹*y)+b*0=y := by simp [ha]
  simpa only [hy,AddChar.zero_apply] using h.symm

/-- Nonzero constant polynomials have character value one: the character is even. -/
theorem kloostermanDirichletChar_even (ψ : AddChar K ℂ) (a b c : K) (hc : c≠0) :
    kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) (C c))=1 := by
  rw [kloostermanDirichletChar_mk_of_coprime ψ a b _
    ((isCoprime_kloostermanDirichletModulus_iff _).mpr (by simpa using And.intro hc hc))]
  simp

/-- The exact linear-polynomial character value, including the two excluded points. -/
theorem kloostermanDirichletChar_linear (ψ : AddChar K ℂ) (a b x : K) :
    kloostermanDirichletChar ψ a b (AdjoinRoot.mk (kloostermanDirichletModulus K) (X-C x))=
      if x≠0 ∧ x≠-1 then ψ (a/x-b/(x+1)) else 0 := by
  have he : IsCoprime (kloostermanDirichletModulus K) (X-C x) ↔ x≠0 ∧ x≠-1 := by
    rw [isCoprime_kloostermanDirichletModulus_iff]
    simp only [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero,sub_ne_zero]
    exact and_congr Iff.rfl ne_comm
  by_cases hx : x≠0 ∧ x≠-1
  · rw [ite_eq_left hx,kloostermanDirichletChar_mk_of_coprime ψ a b _ (he.mpr hx)]
    congr 1
    simp only [derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,eval_sub,eval_X,eval_C,zero_sub,mul_one]
    rw [show (-1-x : K)= -(x+1) by ring]
    simp only [div_neg,neg_div,neg_neg,sub_eq_add_neg]
  · rw [ite_eq_right hx,kloostermanDirichletChar_mk_of_not_coprime ψ a b _ (fun h => hx (he.mp h))]

end
end ChowlaAndTwinPrimeOverFqT
