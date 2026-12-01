module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Jordan's theorem: deviation from the identity of unitary operators

For a unitary `g : E ≃ₗᵢ[ℂ] E` we let `dev g = ‖g - 1‖` (operator norm).  We prove invariance
under conjugation and the commutator estimate `dev ⁅a, b⁆ ≤ 2 · dev a · dev b`.

Blueprint node: T1, input `Jordan` (`BLUEPRINT.md`, section "NS and the T1 overlay"); used by `Quasirandom.lean`.

Reference: C. Jordan, *Mémoire sur les équations différentielles linéaires à intégrale algébrique*, J. reine angew. Math. 84 (1878); Curtis–Reiner, *Representation theory of finite groups and associative algebras*, §36; our own development, no external source copied.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.Jordan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A unitary operator, viewed as a continuous linear map. -/
noncomputable def toCLM (g : E ≃ₗᵢ[ℂ] E) : E →L[ℂ] E :=
  (g.toContinuousLinearEquiv : E →L[ℂ] E)

/-- `toCLM g` acts as `g`. -/
@[simp] lemma toCLM_apply (g : E ≃ₗᵢ[ℂ] E) (x : E) : toCLM g x = g x := rfl

/-- The deviation `‖g - 1‖` of a unitary operator from the identity. -/
noncomputable def dev (g : E ≃ₗᵢ[ℂ] E) : ℝ := ‖toCLM g - 1‖

/-- The deviation `dev g` is nonnegative. -/
lemma dev_nonneg (g : E ≃ₗᵢ[ℂ] E) : 0 ≤ dev g := norm_nonneg _

/-- `‖g x - x‖ ≤ dev g · ‖x‖`. -/
lemma norm_apply_sub_le (g : E ≃ₗᵢ[ℂ] E) (x : E) : ‖g x - x‖ ≤ dev g * ‖x‖ := by
  simpa [dev] using (toCLM g - 1).le_opNorm x

/-- A uniform bound `‖g x - x‖ ≤ r‖x‖` bounds `dev g` by `r`. -/
lemma dev_le_of_forall {g : E ≃ₗᵢ[ℂ] E} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, ‖g x - x‖ ≤ r * ‖x‖) :
    dev g ≤ r :=
  (toCLM g - 1).opNorm_le_bound hr (by simpa using h)

/-- `dev` is invariant under conjugation (inequality form). -/
lemma dev_conj_le (h g : E ≃ₗᵢ[ℂ] E) : dev (h * g * h⁻¹) ≤ dev g := by
  refine dev_le_of_forall (dev_nonneg g) fun x => ?_
  have := norm_apply_sub_le g (h⁻¹ x)
  have e : (h * g * h⁻¹) x - x = h (g (h⁻¹ x) - h⁻¹ x) := by
    simp [LinearIsometryEquiv.coe_mul]
  rw [e, LinearIsometryEquiv.norm_map]
  simpa using this

/-- `dev` is invariant under conjugation. -/
lemma dev_conj (h g : E ≃ₗᵢ[ℂ] E) : dev (h * g * h⁻¹) = dev g := by
  refine le_antisymm (dev_conj_le h g) ?_
  have := dev_conj_le h⁻¹ (h * g * h⁻¹)
  rwa [show h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g by group] at this

/-- `dev (g⁻¹ h) ≤ ‖h - g‖`, stated pointwise: the distance of `g⁻¹ h` from `1`. -/
lemma dev_inv_mul_le (g h : E ≃ₗᵢ[ℂ] E) : dev (g⁻¹ * h) ≤ ‖toCLM h - toCLM g‖ := by
  refine dev_le_of_forall (norm_nonneg _) fun x => ?_
  have e : (g⁻¹ * h) x - x = g⁻¹ (h x - g x) := by
    simp [LinearIsometryEquiv.coe_mul]
  rw [e, LinearIsometryEquiv.norm_map]
  simpa using (toCLM h - toCLM g).le_opNorm x

/-- **Commutator estimate**: `‖⁅a, b⁆ - 1‖ ≤ 2 ‖a - 1‖ ‖b - 1‖`. -/
lemma dev_commutator_le (a b : E ≃ₗᵢ[ℂ] E) : dev (a * b * a⁻¹ * b⁻¹) ≤ 2 * dev a * dev b := by
  refine dev_le_of_forall (by positivity [dev_nonneg a, dev_nonneg b]) fun x => ?_
  set y := a⁻¹ (b⁻¹ x) with hy
  have hx : x = b (a y) := by simp [hy]
  have hyn : ‖y‖ = ‖x‖ := by simp [hy]
  have e : (a * b * a⁻¹ * b⁻¹) x - x
      = (a (b y) - a y - b y + y) - (b (a y) - b y - a y + y) := by
    rw [show (a * b * a⁻¹ * b⁻¹) x = a (b y) by simp [hy, LinearIsometryEquiv.coe_mul]]
    rw [hx]
    abel
  -- (a-1)(b-1) y = a b y - a y - b y + y
  have h1 : ‖a (b y) - a y - b y + y‖ ≤ dev a * dev b * ‖y‖ := by
    have : a (b y) - a y - b y + y = (a (b y - y) - (b y - y)) := by
      simp [map_sub]; abel
    rw [this]
    calc _ ≤ dev a * ‖b y - y‖ := norm_apply_sub_le a _
      _ ≤ dev a * (dev b * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_apply_sub_le b y) (dev_nonneg a)
      _ = _ := by ring
  have h2 : ‖b (a y) - b y - a y + y‖ ≤ dev a * dev b * ‖y‖ := by
    have : b (a y) - b y - a y + y = (b (a y - y) - (a y - y)) := by
      simp [map_sub]; abel
    rw [this]
    calc _ ≤ dev b * ‖a y - y‖ := norm_apply_sub_le b _
      _ ≤ dev b * (dev a * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_apply_sub_le a y) (dev_nonneg b)
      _ = _ := by ring
  rw [e, ← hyn]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ dev a * dev b * ‖y‖ + dev a * dev b * ‖y‖ := add_le_add h1 h2
    _ = _ := by ring

end NikolovSegal.KeyThm.T1.Jordan
