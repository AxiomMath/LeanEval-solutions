module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonCoefficientAlgebra
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeMultiplicativity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityCoefficientParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareBesselScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeFiniteBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspCommonCoefficient
open Complex MeasureTheory Set EffectiveNebentypus AutomorphicLaplacian
open OriginalPoincareBessel PoincareBesselScaling PoincareDomainL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (μ : ℕ → ℝ) (hL : OriginalHeckeNormalization.Laws χ u lam he μ)

include hL in
/-- The actual normalization identity includes the zero first-coefficient branch. -/
lemma twisted_eq (n : ℕ) (hn : 0<n) :
    χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)=
      OriginalHeckeCoefficients.coefficient χ u lam he 1*
        OriginalHeckeNormalization.coefficient χ u lam he n := by
  rw [OriginalHeckeNormalization.coefficient_eq]
  exact CommonCoefficientAlgebra.factor_division _ _ (fun h₁ => by
    rcases hL with h | h
    · exact h.2.2.1 n hn
    · exact (h.1 h₁).elim)

include hL in
/-- Real normalized coefficients, including the identically zero normalized branch. -/
lemma real_coefficient (n : ℕ) (hn : 0<n) :
    ((OriginalHeckeNormalization.coefficient χ u lam he n).re:ℂ)=
      OriginalHeckeNormalization.coefficient χ u lam he n := by
  rcases hL with h | h
  · simp only [OriginalHeckeNormalization.coefficient,h.1,div_zero,zero_re,ofReal_zero]
  · exact h.2.2.2.2.1 n hn

include hL in
lemma conj_coefficient (n : ℕ) (hn : 0<n) :
    conj (OriginalHeckeNormalization.coefficient χ u lam he n)=
      OriginalHeckeNormalization.coefficient χ u lam he n := by
  rw [← real_coefficient χ u lam he μ hL n hn,conj_ofReal]

include hL in
/-- No nonvanishing assumption removes original vectors invisible at good infinity indices. -/
lemma zero_branch (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0) :
    (∀ n : ℕ, 0<n → n.Coprime q → OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)=0) ∧
      ∀ n : ℕ, OriginalHeckeNormalization.coefficient χ u lam he n=0 := by
  refine ⟨?_,fun n => by simp only [OriginalHeckeNormalization.coefficient,h₁,div_zero]⟩
  rcases hL with h | h
  · exact h.2.1
  · exact (h.1 h₁).elim

/-- Signed selected normalization keeps the exact character change of reflection parity. -/
lemma signed_parity (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val) (n : ℤ) :
    χ ((-n:ℤ):ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he (-n)/
      OriginalHeckeCoefficients.coefficient χ u lam he 1 =
    (χ (-1)*c)*(χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he n/
      OriginalHeckeCoefficients.coefficient χ u lam he 1) := by
  rw [OriginalInfinityCoefficientParity.coefficient_parity χ u lam he c hR]
  have hm : χ ((-n:ℤ):ZMod q)=χ (-1)*χ (n:ZMod q) := by
    rw [Int.cast_neg,← neg_one_mul (n:ZMod q),map_mul]
  rw [hm]
  ring

/-- The actual normalized finite cusp Hecke polynomial. -/
def polynomial {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ) : ℂ :=
  ∑i∈s,a i*conj (OriginalHeckeNormalization.coefficient χ u lam he (n i))

include hL in
lemma polynomial_real_coefficients {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
    (hn : ∀i∈s,0<n i) : polynomial χ u lam he s a n=
      ∑i∈s,a i*OriginalHeckeNormalization.coefficient χ u lam he (n i) := by
  unfold polynomial
  apply Finset.sum_congr rfl
  intro i hi
  rw [conj_coefficient χ u lam he μ hL (n i) (hn i hi)]

include hL in
/-- Exact coefficient of the genuine twisted finite common-seed vector, for every canonical order. -/
theorem inner_twisted_vector {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
    (hn : ∀i∈s,0<n i) (φ : ℝ → ℂ) {l b : ℝ} (hl : 0<l)
    (hφ : ∀i,Continuous (seed (n i) φ))
    (hs : ∀i,Function.support (seed (n i) φ)⊆Icc l b) :
    inner ℂ u.val (OriginalFrickeFiniteBessel.twistedVector χ s a n
      (fun i => seed (n i) φ) hφ hl hs)=
      conj (OriginalHeckeCoefficients.coefficient χ u lam he 1)*
        transform (Complex.sqrt (1/4-(lam:ℂ))) 1 φ*polynomial χ u lam he s a n := by
  change inner ℂ u.val (∑i∈s,(a i*conj (χ (n i:ZMod q))) •
    value χ (n i:ℤ) (seed (n i) φ) (hφ i) hl (hs i))=_
  simp only [inner_sum,inner_smul_right]
  calc
    _ = ∑i∈s,(a i*conj (χ (n i:ZMod q)))*
        (conj (OriginalHeckeCoefficients.coefficient χ u lam he (n i:ℤ))*
          transform (Complex.sqrt (1/4-(lam:ℂ))) 1 φ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn0 : (n i:ℤ)≠0 := by exact_mod_cast (hn i hi).ne'
      rw [inner_eq_transform χ u.val _ _ _
        (OriginalHeckeCoefficients.coefficient_spec χ u lam he (n i:ℤ) hn0),
        transform_eq _ (n i) (hn i hi)]
    _ = _ := CommonCoefficientAlgebra.finite_factor s a _ _ _ _ _
      (fun i hi => twisted_eq χ u lam he μ hL (n i) (hn i hi))

end DirichletWeylBound.OriginalCuspCommonCoefficient
