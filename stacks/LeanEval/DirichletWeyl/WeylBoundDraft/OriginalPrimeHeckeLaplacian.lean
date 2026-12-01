module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeFormDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPrimeHeckeLaplacian
open WeightedGradientL2 CompactQuotientL2 EffectiveNebentypus
open AutomorphicClosedForm AutomorphicVariationalResolvent PrimeHeckeFormDomain
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

omit [Fact p.Prime] [NeZero q] in
include hpq in
lemma character_ne_zero (χ : DirichletCharacter ℂ q) : χ (p : ZMod q) ≠ 0 := by
  intro hz
  have h := PrimeHeckeAdjointAlgebra.norm_character_prime p hpq χ
  norm_num [hz] at h

/-- Bounded action of the actual untwisted prime Hecke operator on the original closed form. -/
def formMap (χ : DirichletCharacter ℂ q) :
    FormDomain (character χ) (norm_character χ) →L[ℂ] FormDomain (character χ) (norm_character χ) :=
  (χ (p : ZMod q))⁻¹ • twistedFormMap p hpq χ

lemma inclusion_formMap (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ)) :
    inclusion (character χ) (norm_character χ) (formMap p hpq χ u) =
      PrimeHeckeL2.operator p hpq χ (inclusion (character χ) (norm_character χ) u) := by
  simp only [formMap, smul_apply, map_smul, inclusion_twistedFormMap,
    OriginalPrimeHecke.twisted, smul_smul, inv_mul_cancel₀ (character_ne_zero p hpq χ), one_smul]

lemma norm_formMap_le (χ : DirichletCharacter ℂ q) : ‖formMap p hpq χ‖ ≤ PrimeHeckeL2.bound p q := by
  calc
    ‖formMap p hpq χ‖ ≤ ‖(χ (p : ZMod q))⁻¹‖ * ‖twistedFormMap p hpq χ‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ = ‖twistedFormMap p hpq χ‖ := by
      rw [norm_inv, PrimeHeckeAdjointAlgebra.norm_character_prime p hpq, inv_one, one_mul]
    _ ≤ _ := (norm_twistedFormMap_le p hpq χ).trans (OriginalPrimeHecke.norm_twisted_le p hpq χ)

/-- Every original positive resolvent commutes with the actual untwisted Hecke operator. -/
theorem resolvent_commute (χ : DirichletCharacter ℂ q) (lam : ℝ) (hlam : 0 < lam) (f : DomainL2 q) :
    PrimeHeckeL2.operator p hpq χ (resolvent (character χ) (norm_character χ) lam hlam f) =
      resolvent (character χ) (norm_character χ) lam hlam (PrimeHeckeL2.operator p hpq χ f) := by
  have h := OriginalFormIntertwining.resolvent_commute (character χ) (norm_character χ)
    (OriginalPrimeHecke.twisted p hpq χ) (twistedFormMap p hpq χ)
    (inclusion_twistedFormMap p hpq χ) (PrimeHeckeSymmetry.operator_symmetric p hpq χ)
    (closed_energy p hpq χ) lam hlam f
  have hh := congrArg (fun u : DomainL2 q => (χ (p : ZMod q))⁻¹ • u) h
  simpa only [OriginalPrimeHecke.twisted, smul_apply, map_smul, smul_smul,
    inv_mul_cancel₀ (character_ne_zero p hpq χ), one_smul] using hh

/-- Exact equality of original bounded maps at the original base resolvent R1. -/
theorem base_commute (χ : DirichletCharacter ℂ q) :
    (PrimeHeckeL2.operator p hpq χ).comp (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)) =
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)).comp (PrimeHeckeL2.operator p hpq χ) := by
  apply ContinuousLinearMap.ext
  intro f
  exact resolvent_commute p hpq χ 1 zero_lt_one f

/-- Preservation of the genuine original unbounded domain and equality A(Tf)=T(Af). -/
theorem laplacian_preserves (χ : DirichletCharacter ℂ q)
    (f : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    ∃ hf : PrimeHeckeL2.operator p hpq χ f.val ∈ AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨PrimeHeckeL2.operator p hpq χ f.val,hf⟩ =
          PrimeHeckeL2.operator p hpq χ (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) f) := by
  obtain ⟨x,hx⟩ := f.property
  have ht : AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (PrimeHeckeL2.operator p hpq χ x) = PrimeHeckeL2.operator p hpq χ f.val := by
    exact (resolvent_commute p hpq χ 1 zero_lt_one x).symm.trans
      (congrArg (PrimeHeckeL2.operator p hpq χ) hx)
  have hm : PrimeHeckeL2.operator p hpq χ f.val ∈
      AutomorphicLaplacian.Domain (character χ) (norm_character χ) := ⟨_,ht⟩
  refine ⟨hm, ?_⟩
  change ResolventOperator.operator _ _ ⟨_,hm⟩ = _
  rw [ResolventOperator.apply_of_resolvent_eq _ _ ht hm]
  have hf := ResolventOperator.apply_of_resolvent_eq
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ))
    (AutomorphicLaplacian.base_injective (character χ) (norm_character χ)) hx f.property
  change AutomorphicLaplacian.laplacian (character χ) (norm_character χ) f = x-f.val at hf
  rw [hf, map_sub]

end DirichletWeylBound.OriginalPrimeHeckeLaplacian
