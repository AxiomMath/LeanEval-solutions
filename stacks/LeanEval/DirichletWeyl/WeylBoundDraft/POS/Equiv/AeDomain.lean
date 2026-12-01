module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDualAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspMeans

set_option maxSynthPendingDepth 3

/-!
# Equality in `DomainL2` from a.e. equality of representatives on the principal domain
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus CompactQuotientL2 MeasureTheory
open TernaryThetaPrincipalDomain

/-- Two elements of `DomainL2 N` (trivial character) whose representatives agree a.e. on the principal
domain `domain N` are equal. -/
theorem DomainL2_eq_of_ae_principal {N : ℕ} [NeZero N] (a b : DomainL2 N)
    (h : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) a
      =ᵐ[volume.restrict (domain N)] CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) b) :
    a = b := by
  let F := CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) a
  let G := CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) b
  have hh : ∀ᵐ z : ℍ, z ∈ domain N → F z = G z :=
    (ae_restrict_iff' (measurableSet_domain N)).mp h
  have ht : ∀ᵐ z : ℍ, ∀ g : group N, g • z ∈ domain N → F (g • z) = G (g • z) := by
    rw [ae_all_iff]
    intro g
    exact (tendsto_smul_ae volume g).eventually hh
  have hv : F =ᵐ[volume] G := by
    filter_upwards [ht, ae_covers_subgroupDomain (group N)] with z hz hc
    obtain ⟨g, hg⟩ := hc
    have he := hz g hg
    let g' : effectiveGamma0 N := ⟨g.val, group_le N g.property⟩
    have e1 : g • z = g' • z := rfl
    have a1 := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ N) a g' z
    have a2 := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ N) b g' z
    have he' : character (1 : DirichletCharacter ℂ N) g' * F z = character (1 : DirichletCharacter ℂ N) g' * G z := by
      rw [← a1, ← a2]; exact he
    change F z = G z
    exact mul_left_cancel₀ (WeightedCompactPoincare.character_ne_zero _ g') he'
  apply Lp.ext
  have := (CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ N) a)
  have h2 := (CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ N) b)
  filter_upwards [this, h2, ae_restrict_of_ae hv] with z h1 h2 h3
  rw [← h1, ← h2]; exact h3

/-- The representative of an element of `DomainL2 N` (trivial character) is `Γ₀(N)`-invariant. -/
theorem representative_gamma0_invariant {N : ℕ} [NeZero N] (f : DomainL2 N)
    (g : CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) f (g.val • z) =
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) f z := by
  have h := CuspidalZeroMode.representative_automorphic (1 : DirichletCharacter ℂ N) f
    (gamma0Projection N g) z
  rw [gamma0Projection_smul, character_projection] at h
  rw [ClassicalTwistCuspMeans.trivial_nebentypus, one_mul] at h
  exact h

/-- A `Γ₀(N)`-invariant function is invariant under the principal effective group. -/
theorem invariant_group {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hF : ∀ g : CongruenceSubgroup.Gamma0 N, ∀ z, F (g.val • z) = F z) (g : group N) (z : ℍ) :
    F (g • z) = F z := by
  obtain ⟨a, ha, he⟩ := g.property
  have hg : g • z = a • z := by
    change g.val • z = HyperbolicQuotient.effectiveProjection a • z
    rw [he]
  rw [hg]
  exact hF (TernaryThetaDualAction.principal ⟨a, ha⟩) z

/-- `Γ₀(N)`-invariant functions that agree a.e. on the principal domain agree a.e. -/
theorem ae_eq_of_ae_principal {N : ℕ} [NeZero N] {F G : ℍ → ℂ}
    (hF : ∀ g : CongruenceSubgroup.Gamma0 N, ∀ z, F (g.val • z) = F z)
    (hG : ∀ g : CongruenceSubgroup.Gamma0 N, ∀ z, G (g.val • z) = G z)
    (h : F =ᵐ[volume.restrict (domain N)] G) : F =ᵐ[volume] G := by
  have hh : ∀ᵐ z : ℍ, z ∈ domain N → F z = G z :=
    (ae_restrict_iff' (measurableSet_domain N)).mp h
  have ht : ∀ᵐ z : ℍ, ∀ g : group N, g • z ∈ domain N → F (g • z) = G (g • z) := by
    rw [ae_all_iff]
    intro g
    exact (tendsto_smul_ae volume g).eventually hh
  filter_upwards [ht, ae_covers_subgroupDomain (group N)] with z hz hc
  obtain ⟨g, hg⟩ := hc
  have he := hz g hg
  rwa [invariant_group hF, invariant_group hG] at he

end DirichletWeylBound.POS
