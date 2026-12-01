module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeCharacterTwist

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistedHeckeRecurrence
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Literal positive-index original infinity coefficient, twisted by the character. -/
def coefficient (n : ℕ) : ℂ :=
  HeckeCharacterTwist.twist χ (fun k => OriginalHeckeCoefficients.coefficient χ u lam he (k:ℤ)) n

lemma coefficient_one : coefficient χ u lam he 1=OriginalHeckeCoefficients.coefficient χ u lam he 1 := by
  simp [coefficient,HeckeCharacterTwist.twist]

lemma coefficient_bad {n : ℕ} (hn : ¬ n.Coprime q) : coefficient χ u lam he n=0 :=
  HeckeCharacterTwist.twist_bad χ _ hn

/-- The genuine original normalized prime eigen-equation produces the unit-coefficient recurrence. -/
theorem recurrence (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q) (μ : ℝ)
    (hT : χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ:ℂ) • u.val)
    (n : ℕ) (hn : 0<n) :
    (μ:ℂ)*coefficient χ u lam he n=coefficient χ u lam he (p*n)+
      (if p ∣ n then coefficient χ u lam he (n/p) else 0) := by
  have hp0 := HeckeCharacterTwist.character_ne_zero χ hpq
  have hraw : PrimeHeckeL2.operator p hpq χ u.val=((χ (p:ZMod q))⁻¹*(μ:ℂ)) • u.val := by
    have hh := congrArg (fun v => (χ (p:ZMod q))⁻¹ • v) hT
    simpa only [smul_smul,inv_mul_cancel₀ hp0,one_smul] using hh
  have hr := OriginalHeckeCoefficients.recurrence χ u lam he p hpq _ hraw (n:ℤ)
    (by exact_mod_cast hn.ne')
  have hrn : ((χ (p:ZMod q))⁻¹*(μ:ℂ))*OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)=
      OriginalHeckeCoefficients.coefficient χ u lam he ((p*n:ℕ):ℤ)+
        (χ⁻¹ (p:ZMod q))^2*(if p ∣ n then OriginalHeckeCoefficients.coefficient χ u lam he ((n/p:ℕ):ℤ) else 0) := by
    simpa only [Nat.cast_mul,Int.natCast_dvd_natCast,Int.natCast_ediv] using hr
  have hh := HeckeCharacterTwist.recurrence χ p hpq _
    (fun k => OriginalHeckeCoefficients.coefficient χ u lam he (k:ℤ)) n hrn
  simpa only [coefficient,← mul_assoc,mul_inv_cancel₀ hp0,one_mul] using hh

end DirichletWeylBound.OriginalTwistedHeckeRecurrence
