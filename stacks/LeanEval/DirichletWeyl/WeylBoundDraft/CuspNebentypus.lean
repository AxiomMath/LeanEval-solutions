module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspNebentypus
open KloostermanCosets CuspWidthArithmetic CuspStabilizer CongruenceSubgroup
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : SL2)

/-- The multiplier of the true positive-width translation generator. -/
def multiplier : ℂ := nebentypus χ (generator q σ)

theorem multiplier_formula :
    multiplier χ σ = (χ⁻¹ ((1 + σ 0 0 * σ 1 0 * (width q σ : ℤ) : ℤ) : ZMod q))^2 := by
  rw [multiplier,nebentypus_apply]
  change (χ⁻¹ (((conjugateTranslation σ (width q σ)).val 1 1 : ℤ) : ZMod q))^2 = _
  rw [conjugate_matrix]
  rfl

theorem norm_multiplier : ‖multiplier χ σ‖ = 1 := norm_nebentypus χ _

/-- A genuine singular cusp means the character is trivial on its entire stabilizer. -/
def Singular : Prop := ∀ g : Gamma0 q, g ∈ stabilizer q σ → nebentypus χ g = 1

theorem stabilizer_multiplier (g : Gamma0 q) (hg : g ∈ stabilizer q σ) :
    ∃ n : ℤ, nebentypus χ g = multiplier χ σ ^ n := by
  obtain ⟨n,rfl | rfl⟩ := (stabilizer_shape q σ g).mp hg
  · exact ⟨n, (nebentypus χ).map_zpow _ n⟩
  · refine ⟨n,?_⟩
    rw [map_mul,nebentypus_minusIdentity,one_mul]
    exact (nebentypus χ).map_zpow _ n

theorem singular_iff : Singular χ σ ↔ multiplier χ σ = 1 := by
  constructor
  · intro h
    exact h (generator q σ) (generator_mem q σ)
  · intro h g hg
    obtain ⟨n,hn⟩ := stabilizer_multiplier χ σ g hg
    rw [hn,h,one_zpow]

theorem nonsingular_iff : ¬Singular χ σ ↔ multiplier χ σ ≠ 1 := not_congr (singular_iff χ σ)

end DirichletWeylBound.CuspNebentypus
