module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeStabilizer
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeSymmetry
open OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeAction PrimeHeckeL2
open PrimeHeckeOrbitUnfolding PrimeHeckeStabilizer PrimeHeckeAdjointAlgebra
open MeasureTheory HyperbolicQuotient CompactQuotientL2 CuspidalZeroMode
open scoped Pointwise
variable (p : ℕ) [Fact p.Prime] {q : ℕ} (hpq : p.Coprime q)

include hpq in
/-- The actual transported infinity domain is a zero-stabilizer fundamental domain. -/
lemma transported_fundamental :
    IsFundamentalDomain (stabilizer p (q := q) ((0 : ZMod p) : Index p))
      (real p ∞ • PoincareUnfolding.cosetDomain (stabilizer p (q := q) ∞) (gamma0Domain q)) volume := by
  apply (coset_fundamental p (q := q) ∞).image_of_equiv (MulAction.toPerm (real p ∞))
    (measurePreserving_smul (real p ∞)⁻¹ volume).quasiMeasurePreserving (conjugateEquiv p hpq).symm
  intro k z
  change real p ∞ • ((conjugateEquiv p hpq).symm k • z)=k • (real p ∞ • z)
  have h := conjugate_smul p hpq ((conjugateEquiv p hpq).symm k) z
  simpa only [← show (conjugateEquiv p hpq : _ → _) = conjugate p hpq from rfl,
    Equiv.apply_symm_apply] using h

lemma weightedPair_switch (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) (z : UpperHalfPlane) :
    weightedPair p χ F G ∞ z=(χ⁻¹ (p : ZMod q))^2*
      star (weightedPair p χ G F ((0 : ZMod p) : Index p) (real p ∞ • z)) := by
  rw [weightedPair,weightedPair,weight_infty,weight_coe,one_mul,← inverse_infty,inv_smul_smul]
  simp only [star_mul,star_star]
  ring

include hpq in
lemma integral_switch (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) :
    (∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) ∞) (gamma0Domain q),
      weightedPair p χ F G ∞ z) = (χ⁻¹ (p : ZMod q))^2*
        star (∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) ((0 : ZMod p) : Index p))
          (gamma0Domain q), weightedPair p χ G F ((0 : ZMod p) : Index p) z) := by
  simp_rw [weightedPair_switch p χ F G]
  rw [integral_const_mul]
  congr 1
  calc
    _ = ∫ z in real p ∞ • PoincareUnfolding.cosetDomain (stabilizer p (q := q) ∞) (gamma0Domain q),
        star (weightedPair p χ G F ((0 : ZMod p) : Index p) z) :=
      ((measurePreserving_smul (real p ∞) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) (fun z => star (weightedPair p χ G F ((0 : ZMod p) : Index p) z)) _).symm
    _ = ∫ z in PoincareUnfolding.cosetDomain (stabilizer p (q := q) ((0 : ZMod p) : Index p)) (gamma0Domain q),
        star (weightedPair p χ G F ((0 : ZMod p) : Index p) z) :=
      (transported_fundamental p hpq).setIntegral_eq (coset_fundamental p ((0 : ZMod p) : Index p))
        (fun k z => congrArg star (weightedPair_invariant p hpq χ G F ((0 : ZMod p) : Index p) k z))
    _ = _ := integral_conj

variable [NeZero q]

/-- Exact scalar adjoint pairing for the literal bounded original Hecke operator. -/
lemma inner_adjoint (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) :
    inner ℂ G (operator p hpq χ F)=(χ⁻¹ (p : ZMod q))^2*inner ℂ (operator p hpq χ G) F := by
  rw [inner_unfold p hpq χ F G ∞,← inner_conj_symm (operator p hpq χ G) F,
    inner_unfold p hpq χ G F ((0 : ZMod p) : Index p),integral_switch p hpq χ F G]
  simp only [Complex.star_def,map_mul,map_inv₀,Complex.conj_ofReal]
  ring

/-- The character twist of the genuine original prime Hecke operator is symmetric. -/
lemma operator_symmetric (χ : DirichletCharacter ℂ q) :
    LinearMap.IsSymmetric (OriginalPrimeHecke.twisted p hpq χ).toLinearMap := by
  intro F G
  change inner ℂ (χ (p : ZMod q) • operator p hpq χ F) G =
    inner ℂ F (χ (p : ZMod q) • operator p hpq χ G)
  rw [inner_smul_left,inner_smul_right,inner_adjoint p hpq χ G F]
  have hc : χ⁻¹ (p : ZMod q)=star (χ (p : ZMod q)) := (MulChar.star_apply' χ _).symm
  have hn : χ (p : ZMod q)*star (χ (p : ZMod q))=1 := by
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      norm_character_prime p hpq,one_pow,Complex.ofReal_one]
  rw [hc]
  symm
  calc
    _ = (χ (p : ZMod q)*star (χ (p : ZMod q)))*
      (star (χ (p : ZMod q))*inner ℂ (operator p hpq χ F) G) := by ring
    _ = _ := by rw [hn,one_mul]; rfl

/-- The actual bounded Hecke adjoint, with the character scalar in the correct orientation. -/
lemma adjoint_eq (χ : DirichletCharacter ℂ q) :
    (operator p hpq χ).adjoint=(χ (p : ZMod q))^2 • operator p hpq χ := by
  apply ContinuousLinearMap.ext
  intro F
  apply ext_inner_right ℂ
  intro G
  rw [ContinuousLinearMap.adjoint_inner_left,smul_apply,inner_smul_left,
    inner_adjoint p hpq χ G F]
  simp only [map_pow,← Complex.star_def,MulChar.star_apply']

lemma twisted_selfAdjoint (χ : DirichletCharacter ℂ q) :
    IsSelfAdjoint (OriginalPrimeHecke.twisted p hpq χ) :=
  (operator_symmetric p hpq χ).isSelfAdjoint

end DirichletWeylBound.PrimeHeckeSymmetry
