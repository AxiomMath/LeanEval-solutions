module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EquivariantDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AutomorphicL2Equiv
open HyperbolicQuotient CompactQuotientL2 EquivariantDomainL2 MeasureTheory
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)

/-- Genuine measurable equivariant L² sections, before quotienting by null functions. -/
abbrev Section := {F : UpperHalfPlane → ℂ // Measurable F ∧
  (∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z) ∧
  MemLp F 2 (volume.restrict (gamma0Domain q))}

/-- Equality of measurable sections on the actual upper half plane, modulo hyperbolic null sets. -/
def sectionSetoid : Setoid (Section ρ) where
  r F G := F.val =ᵐ[volume] G.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Restriction to the true measurable fundamental domain descends to section classes. -/
def restriction : Quotient (sectionSetoid ρ) → DomainL2 q :=
  Quotient.lift (fun F => F.property.2.2.toLp F.val) (by
    intro F G h
    apply Lp.ext
    exact F.property.2.2.coeFn_toLp |>.trans
      (((ae_domain_iff ρ F.property.2.1 G.property.2.1).mpr h).trans G.property.2.2.coeFn_toLp.symm))

theorem restriction_injective : Function.Injective (restriction ρ) := by
  intro F G
  refine Quotient.inductionOn₂ F G ?_
  intro f g h
  apply Quotient.sound
  apply (ae_domain_iff ρ f.property.2.1 g.property.2.1).mp
  have he : (f.property.2.2.toLp f.val : UpperHalfPlane → ℂ) =
      (g.property.2.2.toLp g.val : UpperHalfPlane → ℂ) := congrArg (fun z : DomainL2 q => (z : UpperHalfPlane → ℂ)) h
  exact f.property.2.2.coeFn_toLp.symm.trans ((Filter.EventuallyEq.of_eq he).trans g.property.2.2.coeFn_toLp)

theorem restriction_surjective : Function.Surjective (restriction ρ) := by
  intro f
  obtain ⟨F, hm, ha, hF, he⟩ := equivariant_representative ρ f
  exact ⟨Quotient.mk _ ⟨F,hm,ha,hF⟩, he⟩

/-- Explicit equivalence of actual equivariant measurable section classes and the domain Hilbert space. -/
def equivalence : Quotient (sectionSetoid ρ) ≃ DomainL2 q :=
  Equiv.ofBijective (restriction ρ) ⟨restriction_injective ρ, restriction_surjective ρ⟩

/-- The transported Hilbert norm is exactly the true hyperbolic domain L² norm. -/
theorem norm_restriction (F : Section ρ) :
    ‖restriction ρ (Quotient.mk _ F)‖ =
      (eLpNorm F.val 2 (volume.restrict (gamma0Domain q))).toReal :=
  Lp.norm_toLp F.val F.property.2.2

end DirichletWeylBound.AutomorphicL2Equiv
