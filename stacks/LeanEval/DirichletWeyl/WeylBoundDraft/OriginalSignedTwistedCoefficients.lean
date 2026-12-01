module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNormalizedCoefficientGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityCoefficientParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialSubexponential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSignedTwistedCoefficients
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual unnormalized twisted coefficient at every signed integer. -/
def coefficient (n : ℤ) : ℂ := χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he n

lemma zero : coefficient χ u lam he 0=0 := by
  simp only [coefficient,OriginalHeckeCoefficients.coefficient_zero,mul_zero]

/-- The actual twist changes the original reflection parity by chi(-1). -/
lemma parity (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val) (n : ℤ) :
    coefficient χ u lam he (-n)=(χ (-1)*c)*coefficient χ u lam he n := by
  rw [coefficient,OriginalInfinityCoefficientParity.coefficient_parity χ u lam he c hR]
  have hm : χ ((-n:ℤ):ZMod q)=χ (-1)*χ (n:ZMod q) := by
    rw [Int.cast_neg,← neg_one_mul (n:ZMod q),map_mul]
  rw [hm,coefficient]
  ring

lemma exists_bound : ∃ C : ℝ, 0<C ∧ ∀ n : ℤ, ‖coefficient χ u lam he n‖≤C*|(n:ℝ)|^2 := by
  obtain ⟨C,hC,hb⟩ := OriginalInfinityCoefficientGrowth.exists_bound χ u lam he
  refine ⟨C,hC,fun n => ?_⟩
  rw [coefficient,norm_mul]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb n)

lemma subexponential : FourierBesselSmoothSynthesis.Subexponential (coefficient χ u lam he) := by
  obtain ⟨C,hC,hb⟩ := exists_bound χ u lam he
  exact PolynomialSubexponential.of_bound hC 2 hb

variable (μ : ℕ → ℝ)
  (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
include hT

/-- Normalization remains a true identity in the zero-rho1 branch, by actual Hecke recursion. -/
lemma positive (n : ℕ) (hn : 0<n) : coefficient χ u lam he (n:ℤ)=
    OriginalHeckeCoefficients.coefficient χ u lam he 1 *
      OriginalHeckeNormalization.coefficient χ u lam he n := by
  by_cases h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0
  · rw [h₁,zero_mul]
    simpa only [coefficient,OriginalTwistedHeckeRecurrence.coefficient,HeckeCharacterTwist.twist,Int.cast_natCast] using
      OriginalHeckeNormalization.twisted_zero χ u lam he μ hT h₁ n hn
  · rw [OriginalHeckeNormalization.coefficient_eq,coefficient]
    simp only [Int.cast_natCast]
    field_simp

/-- Every signed twisted coefficient vanishes when the true first coefficient is zero. -/
lemma all_zero (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val)
    (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0) (n : ℤ) :
    coefficient χ u lam he n=0 := by
  have hp (n : ℕ) : coefficient χ u lam he (n:ℤ)=0 := by
    by_cases hn : n=0
    · subst n; exact zero χ u lam he
    · rw [positive χ u lam he μ hT n (Nat.pos_of_ne_zero hn),h₁,zero_mul]
  cases n with
  | ofNat n => exact hp n
  | negSucc n =>
    change coefficient χ u lam he (-(↑(n+1):ℤ))=0
    rw [parity χ u lam he c hR,hp,mul_zero]

end DirichletWeylBound.OriginalSignedTwistedCoefficients
