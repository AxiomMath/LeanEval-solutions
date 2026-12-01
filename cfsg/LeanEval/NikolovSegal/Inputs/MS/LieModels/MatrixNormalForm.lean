module

public import LeanEval.NikolovSegal.Inputs.MS.LieModels.Defs

/-!
# Linear model of a matrix group whose automorphisms are `conj g ∘ entrywise σ`

A subgroup `H ≤ GL_n(K)` together with a subgroup `Γ ≤ Aut H` of index `≤ 6` all of whose
elements have the form `x ↦ g · σ(x) · g⁻¹` (`σ` entrywise, `g ∈ GL_n(K)`) has a
`LieC.LinearModel`.
-/

@[expose] public section

namespace NikolovSegal.MS

open LieC

/-- The matrix-group version of the linear-model criterion. -/
theorem nonempty_linearModel_of_matrix_normalForm {n : ℕ} {K : Type} [Field K]
    (H : Subgroup (GL (Fin n) K)) (Γ : Subgroup (MulAut H)) (hΓ : Γ.index ≤ 6)
    (h : ∀ α ∈ Γ, ∃ (g : GL (Fin n) K) (σ : K ≃+* K), ∀ x : H,
      (((α x : H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (g : Matrix (Fin n) (Fin n) K) *
            (((x : H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ *
          ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    Nonempty (LinearModel H n K) := by
  refine ⟨⟨H.subtype, Subtype.val_injective, Γ, hΓ, fun α hα => ?_⟩⟩
  obtain ⟨g, σ, hg⟩ := h α hα
  let m : (Fin n → K) ≃+ (Fin n → K) := AddEquiv.piCongrRight fun _ => σ.toAddEquiv
  have hm : ∀ v i, m v i = σ (v i) := fun v i => rfl
  let gl : (Fin n → K) ≃+ (Fin n → K) :=
    { toFun := fun v => (g : Matrix (Fin n) (Fin n) K).mulVec v
      invFun := fun v => ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v
      left_inv := fun v => by
        simp [Matrix.mulVec_mulVec, ← Units.val_mul]
      right_inv := fun v => by
        simp [Matrix.mulVec_mulVec, ← Units.val_mul]
      map_add' := fun v w => Matrix.mulVec_add _ _ _ }
  refine ⟨σ, m.trans gl, fun a v => ?_, fun s v => ?_⟩
  · show (g : Matrix (Fin n) (Fin n) K).mulVec (m (a • v)) =
      σ a • (g : Matrix (Fin n) (Fin n) K).mulVec (m v)
    have : m (a • v) = σ a • m v := by ext i; simp [hm]
    rw [this, Matrix.mulVec_smul]
  · show (((α s : H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec
        ((g : Matrix (Fin n) (Fin n) K).mulVec (m v)) =
      (g : Matrix (Fin n) (Fin n) K).mulVec
          (m ((((s : H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v))
    have hmv : m ((((s : H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v) =
        ((((s : H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ).mulVec (m v) := by
      ext i
      exact RingHom.map_mulVec σ.toRingHom _ v i
    rw [hmv, hg s, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hc : ∀ w, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec
        ((g : Matrix (Fin n) (Fin n) K).mulVec w) = w := fun w => by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp
    rw [hc]

end NikolovSegal.MS
