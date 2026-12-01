module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineEvenSymmetry
open UpperHalfPlane Complex CongruenceSubgroup
open TernaryThetaLattice TernaryGaussianLattice
open TernaryThetaAffineEvenFinite
open TernaryThetaCosetTranslation (translate)
variable {q : ℕ}

lemma term_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ)
    (v : Lattice (q*q)) : term χ (g.val • z) τ (action g v)=term χ z τ v := by
  rw [term_eq,TernaryThetaAffineFinite.finite_action,TernaryThetaInvariant.term_action,term_eq]

lemma raw_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    raw χ (g.val • z) τ=raw χ z τ := by
  unfold raw
  rw [←(TernaryThetaLattice.reindex g).tsum_eq (fun v=>term χ (g.val • z) τ v)]
  exact tsum_congr (term_action χ g z τ)

lemma normalized_invariant (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (z τ : ℍ) :
    normalized χ (g.val • z) τ=normalized χ z τ := by
  rw [normalized,raw_invariant,normalized]

lemma term_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ z (translate τ) v=term χ z τ v := by
  simp only [term,TernaryThetaSchwartz.gaussian_apply,TernaryThetaCosetTranslation.translate_re,
    TernaryThetaCosetTranslation.translate_im,TernaryThetaCosetTranslation.scalarTerm_translate,
    TernaryThetaAffineOddTranslation.integral_quadratic,TernaryThetaCosetTranslation.e_int,one_mul]

lemma raw_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) : raw χ z (translate τ)=raw χ z τ :=
  tsum_congr (term_translate χ z τ)

lemma normalized_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    normalized χ z (translate τ)=normalized χ z τ := by
  rw [normalized,TernaryThetaCosetTranslation.translate_im,raw_translate,normalized]

end DirichletWeylBound.TernaryThetaAffineEvenSymmetry
