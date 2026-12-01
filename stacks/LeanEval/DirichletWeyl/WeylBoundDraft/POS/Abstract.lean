module

public import Mathlib.Analysis.InnerProductSpace.Basic

set_option maxSynthPendingDepth 3

/-!
# The abstract positivity argument of BLUEPRINT-POS.md (step 7)

Let `E` be a complex inner product space, `V ≤ E` a subspace, `M : E → E` a map (no linearity needed) with
`M F ∈ V` (POS refactor `M` is only defined on a regular class), and `ℓ` a linear
functional. Suppose `F ∈ V` with `ℓ F ≠ 0` represents `ℓ` on `V` up to scalar, in the weak form
"`ℓ v = 0 → ⟪F, v⟫ = 0` for `v ∈ V`". If `⟪F, M F⟫` is a nonnegative real (in the application
`⟪F, M F⟫ = ‖θ* F‖²`) and `ℓ (M F) = c · ℓ F · x` with `c > 0`, then `x ≥ 0`.

In the application `E` = cuspidal L²(Γ₀(q²)\H), `V` = a joint Hecke–Laplace–reflection eigenspace,
`M = θ ∘ θ*` (Shimura ∘ Shintani lift), `ℓ` = first Fourier coefficient, `F` = the twist `u ⊗ χ`,
and `x` = the central value `L(1/2, u ⊗ χ)`.
-/

@[expose] public section

namespace DirichletWeylBound.POS

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Abstract positivity.** See the module docstring. Proof: put `α = ℓ (M F) / ℓ F`; then
`v = M F - α • F ∈ V` has `ℓ v = 0`, so `⟪F, v⟫ = 0`, i.e. `⟪F, M F⟫ = α ‖F‖²`; hence `α = r / ‖F‖² ≥ 0`
and `x = α / c ≥ 0`. -/
theorem nonneg_of_firstCoefficient_relation (V : Submodule ℂ E) (M : E → E)
    (ℓ : E →ₗ[ℂ] ℂ) {F : E} (hFV : F ∈ V) (hMV : M F ∈ V) (hℓF : ℓ F ≠ 0)
    (horth : ∀ v ∈ V, ℓ v = 0 → ⟪F, v⟫_ℂ = 0)
    {r : ℝ} (hr : 0 ≤ r) (hpsd : ⟪F, M F⟫_ℂ = (r : ℂ))
    {c x : ℝ} (hc : 0 < c) (hrel : ℓ (M F) = (c : ℂ) * ℓ F * (x : ℂ)) :
    0 ≤ x := by
  set α : ℂ := ℓ (M F) / ℓ F with hα
  have hv : F ∈ V ∧ M F - α • F ∈ V := ⟨hFV, V.sub_mem hMV (V.smul_mem α hFV)⟩
  have hℓv : ℓ (M F - α • F) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hα]; field_simp; ring
  have h0 := horth _ hv.2 hℓv
  rw [inner_sub_right, inner_smul_right, hpsd, sub_eq_zero] at h0
  have hF : F ≠ 0 := fun h => hℓF (by simp [h])
  have hαx : α = (c : ℂ) * x := by
    rw [hα, hrel]; field_simp
  have hn : (0 : ℝ) < ‖F‖ ^ 2 := by positivity
  rw [inner_self_eq_norm_sq_to_K, hαx] at h0
  have h1 : r = c * x * ‖F‖ ^ 2 := by
    apply Complex.ofReal_injective
    simpa using h0
  by_contra hx
  push Not at hx
  have : c * x * ‖F‖ ^ 2 < 0 := by
    have := mul_neg_of_pos_of_neg hc hx
    exact mul_neg_of_neg_of_pos this hn
  linarith

end DirichletWeylBound.POS
