module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.EquivariantDomainL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspCoordinateAutomorphy
open Matrix Matrix.SpecialLinearGroup KloostermanCosets CuspWidthArithmetic CuspStabilizer
open CuspScaling CuspNebentypus CongruenceSubgroup EffectiveNebentypus
open CompactQuotientL2 HyperbolicQuotient MeasureTheory OnePoint
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual quotient function expressed in the width-normalized cusp coordinate. -/
def coordinate (F : UpperHalfPlane → ℂ) (σ : KloostermanCosets.SL2) (z : UpperHalfPlane) : ℂ := F (scaling q σ • z)

theorem unit_translation (z : UpperHalfPlane) :
    mapGL ℝ (translation 1) • z = (1:ℝ) +ᵥ z := by
  change translation 1 • z = _
  rw [translation_eq_T_zpow]
  simpa only [Int.cast_one] using UpperHalfPlane.modular_T_zpow_smul z 1

/-- The true character multiplier gives quasiperiodicity in every cusp coordinate. -/
theorem quasiperiodic {F : UpperHalfPlane → ℂ}
    (hF : ∀ g : Gamma0 q, ∀ z : UpperHalfPlane, F (g • z) = nebentypus χ g * F z)
    (σ : KloostermanCosets.SL2) (z : UpperHalfPlane) :
    coordinate (q := q) F σ ((1:ℝ) +ᵥ z) = multiplier χ σ * coordinate (q := q) F σ z := by
  have he : scaling q σ * mapGL ℝ (translation 1) = mapGL ℝ (generator q σ).val * scaling q σ :=
    (mul_inv_eq_iff_eq_mul).mp (scaling_conjugates q σ)
  change F (scaling q σ • ((1:ℝ) +ᵥ z)) = _
  rw [← unit_translation,← mul_smul,he,mul_smul]
  exact hF (generator q σ) (scaling q σ • z)

/-- Singular cusps give actual period one. -/
theorem periodic {F : UpperHalfPlane → ℂ}
    (hF : ∀ g : Gamma0 q, ∀ z : UpperHalfPlane, F (g • z) = nebentypus χ g * F z)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (z : UpperHalfPlane) :
    coordinate (q := q) F σ ((1:ℝ) +ᵥ z) = coordinate (q := q) F σ z := by
  rw [quasiperiodic χ hF,(singular_iff χ σ).mp hs,one_mul]

/-- Every actual quotient L² vector has a measurable representative with these laws at all cusps. -/
theorem quotient_representative (f : DomainL2 q) :
    ∃ F : UpperHalfPlane → ℂ, Measurable F ∧
      (∃ hF : MemLp F 2 (volume.restrict (gamma0Domain q)), hF.toLp F = f) ∧
      (∀ σ : KloostermanCosets.SL2, ∀ z : UpperHalfPlane,
        coordinate (q := q) F σ ((1:ℝ) +ᵥ z) = multiplier χ σ * coordinate (q := q) F σ z) := by
  obtain ⟨F,hm,ha,hF,hval⟩ := EquivariantDomainL2.equivariant_representative (character χ) f
  refine ⟨F,hm,⟨hF,hval⟩,?_⟩
  apply quasiperiodic χ
  intro g z
  rw [← gamma0Projection_smul,ha,character_projection]

/-- Width-normalized matrices for the finite atlas still cover every rational projective cusp. -/
theorem finite_complete (c : OnePoint ℚ) :
    ∃ i : RationalCuspAtlas.Orbits q, ∃ g : Gamma0 q,
      mapGL ℝ g.val • (scaling q (RationalCuspAtlas.matrix i) • (∞ : OnePoint ℝ)) = OnePoint.map Rat.cast c := by
  obtain ⟨i,g,h⟩ := RationalCuspAtlas.rational_complete (q := q) c
  refine ⟨i,g,?_⟩
  rw [scaling_infty]
  exact h

end DirichletWeylBound.CuspCoordinateAutomorphy
