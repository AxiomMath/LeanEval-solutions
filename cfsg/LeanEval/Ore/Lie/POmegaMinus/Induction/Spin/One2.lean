module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One1

/-!
# `m = 1`: stabiliser elements are rotations or reflections of the anisotropic plane
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal
open CFSG.LeanEval.Ore.OmegaMinus.Base

variable {K : Type} [Field K] [Finite K] {b c : K} [Fact (Irreducible (fp b c))]

/-- a "square-rotation" stabiliser element lies in `Ω⁻₄` -/
theorem rot_mem_omega {s : Matrix.GeneralLinearGroup (Idx 1) K} {θ α : F b c} (hα : α ≠ 0)
    (hσ : α * sg b c α = 1) (hsq : α ^ 2 = θ)
    (hform : IsStabForm b c (s : Matrix (Idx 1) (Idx 1) K) θ false) : s ∈ OmegaM 1 K b c := by
  have hs : sg b c α = α⁻¹ := sg_inv_of_norm b c hσ
  let C : SpecialLinearGroup (Fin 2) (F b c) := ⟨CM b c α, det_CM b c hα⟩
  have hC : (C : Matrix (Fin 2) (Fin 2) (F b c)) = CM b c α := rfl
  have key : s = rho b c C := gl_ext (fun v => by
    apply Phi_inj b c
    rw [hform, rho_mulVec, act_spec, hC, Mfun_false, CM_conj]
    ext i j
    have h0 : θ = α ^ 2 := hsq.symm
    fin_cases i <;> fin_cases j <;> simp [hs, h0, map_inv₀, sg_sg]
    all_goals first | (left; rw [mul_inv_cancel₀ (pow_ne_zero 2 hα), mul_inv_cancel₀ hα]) | (left; ring) | (left; rw [sq, mul_inv]) | rw [inv_mul_cancel₀ hα, one_mul])
  rw [key]
  exact rho_mem_omega b c C

/-- reflections in `wvec ω` as matrices: the stabiliser element with `ε = true`. -/
theorem stab_true_eq_reflect {s : Matrix.GeneralLinearGroup (Idx 1) K} {θ ω : F b c} (hω : ω ≠ 0)
    (hθ : θ = -(ω / sg b c ω)) (hform : IsStabForm b c (s : Matrix (Idx 1) (Idx 1) K) θ true)
    (hN : θ * sg b c θ = 1) (v : Idx 1 → K) :
    (s : Matrix (Idx 1) (Idx 1) K) *ᵥ v = reflect (qs 1 K b c) (wvec b c ω) v := by
  apply Phi_inj b c
  rw [hform v, Mfun_true, Phi_eq b c (reflect (qs 1 K b c) (wvec b c ω) v), Wv_reflect ω hω,
    (reflect_xy ω hω v).1, (reflect_xy ω hω v).2, Phi_eq b c v]
  ext i j
  have hsω : sg b c ω ≠ 0 := fun h => hω (sg_eq_zero b c h)
  fin_cases i <;> fin_cases j <;> simp [hθ, sg_sg]
  all_goals first | (left; exact (sg_sg b c _).symm) | field_simp

end CFSG.LeanEval.Ore.OmegaMinus
