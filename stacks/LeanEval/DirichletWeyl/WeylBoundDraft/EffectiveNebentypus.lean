module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EffectiveNebentypus
open HyperbolicQuotient KloostermanCosets

theorem kernel_le {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (gamma0Projection q).ker ≤ (nebentypus χ).toHomUnits.ker := by
  rw [MonoidHom.ker_toHomUnits]
  intro g hg
  apply MonoidHom.mem_ker.mpr
  rcases (gamma0Projection_eq_one_iff g).mp (MonoidHom.mem_ker.mp hg) with h | h
  · have he : g = 1 := Subtype.ext h
    rw [he, map_one]
  · have he : g = minusIdentity q := Subtype.ext h
    rw [he, nebentypus_minusIdentity]

/-- The actual chi^(-2) character descended through the effective central quotient. -/
def character {q : ℕ} (χ : DirichletCharacter ℂ q) : effectiveGamma0 q →* ℂ :=
  (Units.coeHom ℂ).comp ((gamma0Projection q).liftOfSurjective
    (gamma0Projection_surjective q) ⟨(nebentypus χ).toHomUnits, kernel_le χ⟩)

@[simp] theorem character_projection {q : ℕ} (χ : DirichletCharacter ℂ q)
    (g : CongruenceSubgroup.Gamma0 q) :
    character χ (gamma0Projection q g) = nebentypus χ g := by
  simp [character]

theorem norm_character {q : ℕ} (χ : DirichletCharacter ℂ q)
    (g : effectiveGamma0 q) : ‖character χ g‖ = 1 := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective q g
  rw [character_projection, norm_nebentypus]

/-- Genuine matrix covariance is equivalent to covariance on the effective quotient. -/
theorem automorphic {q : ℕ} (χ : DirichletCharacter ℂ q) {F : UpperHalfPlane → ℂ}
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 q) z, F (g.val • z) = nebentypus χ g * F z)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    F (g • z) = character χ g * F z := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective q g
  simpa only [gamma0Projection_smul, character_projection] using! hF a z

end DirichletWeylBound.EffectiveNebentypus
