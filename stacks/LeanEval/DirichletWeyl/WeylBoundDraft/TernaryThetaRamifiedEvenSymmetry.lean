module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedEvenSymmetry
open UpperHalfPlane Complex CongruenceSubgroup
open TernaryThetaLattice TernaryGaussianLattice
open TernaryThetaRamifiedEvenFinite
open TernaryThetaCosetTranslation (translate)
variable {q : ℕ}

lemma term_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ)
    (v : Lattice (q*q)) : term χ (g.val • z) τ (action g v)=term χ z τ v := by
  rw [term_eq,TernaryThetaRamifiedOddFinite.finite_action,TernaryThetaInvariant.term_action,term_eq]

lemma raw_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    raw χ (g.val • z) τ=raw χ z τ := by
  unfold raw
  rw [←(TernaryThetaLattice.reindex g).tsum_eq (fun v=>term χ (g.val • z) τ v)]
  exact tsum_congr (term_action χ g z τ)

lemma normalized_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    normalized χ (g.val • z) τ=normalized χ z τ := by
  rw [normalized,raw_invariant,normalized]

lemma term_reflection (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ (J • z) τ (TernaryThetaOddFinite.reflection (q*q) v)=χ (-1)*term χ z τ v := by
  simp only [term,TernaryThetaRamifiedOddFinite.finite_reflection,TernaryThetaOddFinite.real_reflection,
    TernaryThetaSchwartz.gaussian_apply,TernaryThetaSourceReflection.scalar_reflection,mul_assoc]

lemma raw_reflection (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ (J • z) τ=χ (-1)*raw χ z τ := by
  unfold raw
  rw [←(TernaryThetaOddFinite.reflection (q*q)).tsum_eq (fun v=>term χ (J • z) τ v)]
  simp_rw [term_reflection,tsum_mul_left]

lemma normalized_reflection (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    normalized χ (J • z) τ=χ (-1)*normalized χ z τ := by
  rw [normalized,raw_reflection,normalized]
  ring

lemma term_negation (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ z τ (TernaryThetaRamifiedOddParity.negation (q*q) v)=χ (-1)*term χ z τ v := by
  simp only [term,TernaryThetaRamifiedOddParity.finite_negation,
    TernaryThetaRamifiedOddParity.real_negation,TernaryThetaSchwartz.gaussian_apply,
    TernaryThetaOddSchwartz.scalar_neg,mul_assoc]

lemma raw_negation (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ z τ=χ (-1)*raw χ z τ := by
  unfold raw
  conv_lhs => rw [←(TernaryThetaRamifiedOddParity.negation (q*q)).tsum_eq (fun v=>term χ z τ v)]
  simp_rw [term_negation,tsum_mul_left]

/-- The even-real original-character kernel vanishes for odd χ. -/
lemma raw_zero_of_odd (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1) (z τ : ℍ) :
    raw χ z τ=0 := by
  have h := raw_negation χ z τ
  rw [hχ,neg_one_mul] at h
  have h2 : (2:ℂ)*raw χ z τ=0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma normalized_zero_of_odd (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1) (z τ : ℍ) :
    normalized χ z τ=0 := by rw [normalized,raw_zero_of_odd χ hχ,mul_zero]

/-- The previously frozen odd-real kernel vanishes in the present even-character branch. -/
lemma odd_kernel_zero_of_even (χ : DirichletCharacter ℂ q) (hχ : χ (-1)=1) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.normalized χ z τ=0 :=
  TernaryThetaRamifiedOddParity.normalized_zero_of_even χ hχ z τ

lemma term_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ z (translate τ) v=term χ z τ v := by
  simp only [term,TernaryThetaSchwartz.gaussian_apply,TernaryThetaCosetTranslation.translate_re,
    TernaryThetaCosetTranslation.translate_im,TernaryThetaCosetTranslation.scalarTerm_translate,
    TernaryThetaRamifiedOddTranslation.integral_quadratic,TernaryThetaCosetTranslation.e_int,one_mul]

lemma raw_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) : raw χ z (translate τ)=raw χ z τ :=
  tsum_congr (term_translate χ z τ)

lemma normalized_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    normalized χ z (translate τ)=normalized χ z τ := by
  rw [normalized,TernaryThetaCosetTranslation.translate_im,raw_translate,normalized]

open EffectiveNebentypus AutomorphicLaplacian
variable [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Exact source reflection for the original Gauss-twisted even vector paired with the even-real kernel. -/
lemma original_pairing_reflection (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hR : OriginalReflection.operator χ u.val=u.val) (hχ : χ (-1)=1) (z τ : ℍ) :
    star (OriginalGaussTwist.function χ u lam he (J • z))*normalized χ (J • z) τ=
      star (OriginalGaussTwist.function χ u lam he z)*normalized χ z τ := by
  have hp := OriginalGaussTwistSymmetry.parity χ u lam he hc 1 (by simpa using hR) z
  simp only [hχ,mul_one,one_mul] at hp
  rw [hp,normalized_reflection,hχ,one_mul]

end DirichletWeylBound.TernaryThetaRamifiedEvenSymmetry
