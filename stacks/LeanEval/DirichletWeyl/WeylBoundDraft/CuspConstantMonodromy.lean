module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateAutomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspConstantMonodromy
open Complex CuspNebentypus CuspCoordinateAutomorphy
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)

/-- The genuine scalar fiber allowed for a translation-invariant constant mode at this cusp. -/
def constantSpace : Submodule ℂ ℂ :=
  ((multiplier χ σ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) - LinearMap.id).ker

lemma mem_constantSpace (c : ℂ) : c ∈ constantSpace χ σ ↔ multiplier χ σ*c=c := by
  change multiplier χ σ*c-c=0 ↔ _
  exact sub_eq_zero

lemma singular_eq_top (hs : Singular χ σ) : constantSpace χ σ=⊤ := by
  ext c
  simp only [mem_constantSpace, (singular_iff χ σ).mp hs, one_mul, Submodule.mem_top]

/-- Nontrivial actual stabilizer monodromy admits no invariant constant frequency. -/
theorem nonsingular_eq_bot (hs : ¬Singular χ σ) : constantSpace χ σ=⊥ := by
  ext c
  rw [mem_constantSpace, Submodule.mem_bot]
  constructor
  · intro h
    have hz : (multiplier χ σ-1)*c=0 := by linear_combination h
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ((nonsingular_iff χ σ).mp hs))
  · rintro rfl
    simp

lemma constant_eq_zero (hs : ¬Singular χ σ) (c : ℂ) (hc : multiplier χ σ*c=c) : c=0 := by
  have h := (mem_constantSpace χ σ c).mpr hc
  rw [nonsingular_eq_bot χ σ hs, Submodule.mem_bot] at h
  exact h

/-- Actual automorphic cusp sections constant in the horizontal variable vanish at a nonsingular cusp. -/
theorem coordinate_constant_zero {F : UpperHalfPlane → ℂ}
    (hF : ∀ a : CongruenceSubgroup.Gamma0 q, ∀ z : UpperHalfPlane,
      F (a • z)=KloostermanCosets.nebentypus χ a*F z)
    (hs : ¬Singular χ σ) (z : UpperHalfPlane)
    (hc : ∀ x : ℝ, coordinate (q:=q) F σ (x +ᵥ z)=coordinate (q:=q) F σ z) :
    coordinate (q:=q) F σ z=0 := by
  apply constant_eq_zero χ σ hs
  exact (quasiperiodic χ hF σ z).symm.trans (hc 1)

end DirichletWeylBound.CuspConstantMonodromy
