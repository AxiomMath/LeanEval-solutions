module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistSymmetry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddParity
open UpperHalfPlane Complex TernaryThetaLattice TernaryGaussianLattice
open TernaryThetaRamifiedOddFinite TernaryThetaOddSchwartz

/-- Actual simultaneous negation of all three original lattice coordinates. -/
def negation (N : ℕ) : Lattice N ≃ Lattice N where
  toFun v := ⟨-v.val,by simpa using dvd_neg.mpr v.property⟩
  invFun v := ⟨-v.val,by simpa using dvd_neg.mpr v.property⟩
  left_inv v := Subtype.ext (neg_neg _)
  right_inv v := Subtype.ext (neg_neg _)

lemma real_negation (N : ℕ) (v : Lattice N) : real (negation N v).val= -real v.val := by
  funext i
  change ((-v.val i:ℤ):ℝ)= -(v.val i:ℝ)
  exact Int.cast_neg _

variable {q : ℕ}

lemma finite_negation (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    finite χ (negation (q*q) v)=χ (-1)*finite χ v := by
  change χ ((-v.val 0:ℤ):ZMod q)=χ (-1)*χ (v.val 0:ZMod q)
  rw [Int.cast_neg,neg_eq_neg_one_mul,map_mul]

lemma term_negation (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ z τ (negation (q*q) v)=(-χ (-1))*term χ z τ v := by
  rw [term,finite_negation,real_negation,test_neg,term]
  ring

lemma raw_negation (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ z τ=(-χ (-1))*raw χ z τ := by
  unfold raw
  conv_lhs => rw [←(negation (q*q)).tsum_eq (fun v=>term χ z τ v)]
  simp_rw [term_negation,tsum_mul_left]

/-- The odd real Schwartz branch correctly vanishes for an even finite character. -/
lemma raw_zero_of_even (χ : DirichletCharacter ℂ q) (hχ : χ (-1)=1) (z τ : ℍ) :
    raw χ z τ=0 := by
  have h := raw_negation χ z τ
  rw [hχ,neg_one_mul] at h
  have h2 : (2:ℂ)*raw χ z τ=0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma normalized_zero_of_even (χ : DirichletCharacter ℂ q) (hχ : χ (-1)=1) (z τ : ℍ) :
    normalized χ z τ=0 := by rw [normalized,raw_zero_of_even χ hχ,mul_zero]

lemma raw_odd (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1) (z τ : ℍ) :
    raw χ (J • z) τ= -raw χ z τ := by rw [raw_reflection,hχ,neg_one_mul]

lemma normalized_odd (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1) (z τ : ℍ) :
    normalized χ (J • z) τ= -normalized χ z τ := by rw [normalized_reflection,hχ,neg_one_mul]

open EffectiveNebentypus AutomorphicLaplacian
variable [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The original even Maass vector and odd χ now give a source-EVEN actual theta pairing. -/
lemma original_pairing_reflection (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hR : OriginalReflection.operator χ u.val=u.val) (hχ : χ (-1)= -1) (z τ : ℍ) :
    star (OriginalGaussTwist.function χ u lam he (J • z))*normalized χ (J • z) τ=
      star (OriginalGaussTwist.function χ u lam he z)*normalized χ z τ := by
  have hp := OriginalGaussTwistSymmetry.parity χ u lam he hc 1 (by simpa using hR) z
  simp only [hχ,mul_one,neg_one_mul] at hp
  rw [hp,normalized_odd χ hχ,star_neg,neg_mul_neg]

end DirichletWeylBound.TernaryThetaRamifiedOddParity
