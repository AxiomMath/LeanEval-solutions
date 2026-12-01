module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCommutationPoints

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeCommutation
open OnePoint PrimeHeckeRepresentatives PrimeHeckeAction PrimeHeckeCommutationPoints
open KloostermanCosets
open scoped MatrixGroups
variable (p l : ℕ) [Fact p.Prime] [Fact l.Prime] {q : ℕ}

lemma sum_comp_formula (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    sum p χ (sum l χ F) z =
      (∑ b : ZMod p, ∑ c : ZMod l, F (real l (c : Index l) • (real p (b : Index p) • z)))+
      (χ⁻¹ (l : ZMod q))^2*(∑ b : ZMod p, F (real l ∞ • (real p (b : Index p) • z)))+
      (χ⁻¹ (p : ZMod q))^2*(∑ c : ZMod l, F (real l (c : Index l) • (real p ∞ • z)))+
      (χ⁻¹ (p : ZMod q))^2*(χ⁻¹ (l : ZMod q))^2*F (real l ∞ • (real p ∞ • z)) := by
  rw [sum_formula]
  simp_rw [sum_formula]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

lemma sum_commute (hpl : p.Coprime l) (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) (z : UpperHalfPlane) :
    sum p χ (sum l χ F) z=sum l χ (sum p χ F) z := by
  rw [sum_comp_formula,sum_comp_formula,finite_finite_sum p l F z,
    mixed_sum p l hpl.symm F hF z,mixed_sum l p hpl F hF z,infinite_infinite_point p l z]
  ring

lemma sum_const_mul (χ : DirichletCharacter ℂ q) (a : ℂ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    sum p χ (fun w => a*F w) z=a*sum p χ F z := by
  simp only [sum]
  simp_rw [mul_left_comm _ a]
  rw [Finset.mul_sum]

/-- The exact normalized finite formulas commute on all integer-periodic functions. -/
lemma apply_commute_coprime (hpl : p.Coprime l) (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) :
    PrimeHeckeAction.apply p χ (PrimeHeckeAction.apply l χ F)=
      PrimeHeckeAction.apply l χ (PrimeHeckeAction.apply p χ F) := by
  funext z
  change (Real.sqrt p : ℂ)⁻¹*sum p χ (fun w => (Real.sqrt l : ℂ)⁻¹*sum l χ F w) z =
    (Real.sqrt l : ℂ)⁻¹*sum l χ (fun w => (Real.sqrt p : ℂ)⁻¹*sum p χ F w) z
  rw [sum_const_mul,sum_const_mul,sum_commute p l hpl χ F hF z]
  ring

/-- Pairwise pointwise commutation, including the equal-prime case. -/
lemma apply_commute (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (n : ℤ) z, F (translation n • z)=F z) :
    PrimeHeckeAction.apply p χ (PrimeHeckeAction.apply l χ F)=
      PrimeHeckeAction.apply l χ (PrimeHeckeAction.apply p χ F) := by
  by_cases he : p=l
  · subst l; rfl
  · exact apply_commute_coprime p l ((Nat.coprime_primes Fact.out Fact.out).mpr he) χ F hF

/-- In particular the genuine original nebentypus transformation law implies pointwise commutation. -/
lemma apply_commute_automorphic (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 q) z, F (g.val • z)=nebentypus χ g*F z) :
    PrimeHeckeAction.apply p χ (PrimeHeckeAction.apply l χ F)=
      PrimeHeckeAction.apply l χ (PrimeHeckeAction.apply p χ F) := by
  apply apply_commute p l χ F
  intro n z
  simpa only [nebentypus_translation,one_mul] using! hF (translationGamma0 q n) z

end DirichletWeylBound.PrimeHeckeCommutation
