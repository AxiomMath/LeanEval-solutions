module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspIntegralTransition
open Matrix Matrix.SpecialLinearGroup KloostermanCosets CuspWidthArithmetic CuspStabilizer
open CongruenceSubgroup CuspNebentypus OnePoint
open scoped MatrixGroups
variable {q : ℕ}

/-- Every actual integral change between equivalent cusps is a signed integral translation. -/
theorem triangular (τ σ : SL2) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp τ = cusp σ) :
    ∃ n : ℤ, τ⁻¹ * g.val⁻¹ * σ = translation n ∨
      τ⁻¹ * g.val⁻¹ * σ = -translation n := by
  apply (triangular_iff _).mp
  apply (infinity_iff _).mp
  simp only [map_mul,map_inv,mul_smul,inv_smul_eq_iff]
  exact hc.symm

/-- Integral cusp equivalence conjugates the actual parabolic translations with the same parameter. -/
theorem conjugateTranslation_eq (τ σ : SL2) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp τ = cusp σ) (m : ℤ) :
    conjugateTranslation σ m = g.val * conjugateTranslation τ m * g.val⁻¹ := by
  obtain ⟨n,hn | hn⟩ := triangular τ σ g hc
  all_goals
    have he : σ = g.val * τ * (τ⁻¹ * g.val⁻¹ * σ) := by group
    rw [he,hn]
    simp only [conjugateTranslation,_root_.mul_inv_rev,translation_eq_T_zpow]
  · group
  · simp only [mul_neg,neg_mul,inv_neg,neg_neg]
    group

variable [NeZero q]

/-- True cusp widths are invariant under the original integral Gamma0 equivalence. -/
theorem width_eq (τ σ : SL2) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp τ = cusp σ) : width q σ = width q τ := by
  have h (m : ℤ) : conjugateTranslation σ m ∈ Gamma0 q ↔ conjugateTranslation τ m ∈ Gamma0 q := by
    rw [conjugateTranslation_eq τ σ g hc]
    exact (Gamma0 q).mul_mem_cancel_right (inv_mem g.property) |>.trans
      ((Gamma0 q).mul_mem_cancel_left g.property)
  apply Nat.dvd_antisymm
  · exact_mod_cast (conjugate_mem_iff q σ (width q τ)).mp
      ((h _).mpr ((conjugate_mem_iff q τ _).mpr dvd_rfl))
  · exact_mod_cast (conjugate_mem_iff q τ (width q σ)).mp
      ((h _).mp ((conjugate_mem_iff q σ _).mpr dvd_rfl))

omit [NeZero q] in
/-- Singularity is invariant under genuine Gamma0 cusp equivalence. -/
theorem singular (χ : DirichletCharacter ℂ q) (τ σ : SL2) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp τ = cusp σ) (hs : Singular χ σ) : Singular χ τ := by
  intro a ha
  have hb : g*a*g⁻¹ ∈ stabilizer q σ := by
    change mapGL ℝ (g*a*g⁻¹).val • cusp σ = cusp σ
    rw [← hc]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,mul_smul,inv_smul_smul]
    exact congrArg (fun z : OnePoint ℝ => mapGL ℝ g.val • z) ha
  have hh := hs (g*a*g⁻¹) hb
  have hg : nebentypus χ g ≠ 0 := by
    intro hz
    have hn := norm_nebentypus χ g
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  simp only [map_mul,map_inv] at hh
  calc nebentypus χ a = nebentypus χ g * nebentypus χ a * (nebentypus χ g)⁻¹ := by
         rw [mul_right_comm,mul_inv_cancel₀ hg,one_mul]
       _ = 1 := hh

end DirichletWeylBound.CuspIntegralTransition
