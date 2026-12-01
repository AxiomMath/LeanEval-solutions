module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Eich
public import LeanEval.Ore.Lie.POmegaMinus.Torus
public import LeanEval.Ore.Lie.POmegaMinus.Block

/-!
# The hyperbolic torus element `D_α` (e₀ ↦ α e₀, f₀ ↦ α⁻¹ f₀), and its squares in Ω
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.Tri

variable {m : ℕ} {K : Type} [Field K]

/-- Diagonal data of `D_α`. -/
@[expose] def dtS (m : ℕ) (α : Kˣ) : Fin (m + 1) → Kˣ := Function.update (fun _ => 1) 0 α

/-- The torus element acting by `α` on `e₀`, `α⁻¹` on `f₀`, trivially elsewhere. -/
@[expose] noncomputable def Dt (m : ℕ) (K : Type) [Field K] (α : Kˣ) : GL (Idx (m + 1)) K :=
  diagGL (daOf (dtS m α))

theorem iso_of_isoG' (b c : K) {A : GL (Idx m) K} (h : A ∈ IsoG (Q m K b c)) :
    A ∈ Iso m K b c := by
  show A ∈ CFSG.MatrixModel.isometryCore (Q m K b c)
  rw [isometryCore_eq_isoG]; exact h

theorem isoG_of_iso' (b c : K) {A : GL (Idx m) K} (h : A ∈ Iso m K b c) :
    A ∈ IsoG (Q m K b c) := by
  have : A ∈ CFSG.MatrixModel.isometryCore (Q m K b c) := h
  rwa [isometryCore_eq_isoG] at this

theorem diagGL_mul' {ι : Type} [Fintype ι] [DecidableEq ι] (x y : ι → Kˣ) :
    (diagGL (fun k => x k * y k) : GL ι K) = diagGL x * diagGL y := by
  refine Units.ext ?_
  simp [coe_diagGL, Matrix.diagonal_mul_diagonal]

theorem act_Dt_apply (α : Kˣ) (x : Idx (m + 1) → K) (k : Idx (m + 1)) :
    act (Dt m K α) x k = (daOf (dtS m α) k : K) * x k := by
  unfold act Dt
  rw [coe_diagGL, mulVec_diagonal]

theorem Dt_E0 (α : Kˣ) : act (Dt m K α) (E0 m) = (α : K) • E0 m := by
  funext k
  rw [act_Dt_apply]
  rcases k with i | i | j <;>
    simp [E0, daOf, dtS, Pi.single_apply, Function.update_apply] <;>
    (by_cases hi : i = 0 <;> simp [hi])

theorem Dt_F0 (α : Kˣ) : act (Dt m K α) (F0 m) = ((α⁻¹ : Kˣ) : K) • F0 m := by
  funext k
  rw [act_Dt_apply]
  rcases k with i | i | j <;>
    simp [F0, daOf, dtS, Pi.single_apply, Function.update_apply] <;>
    (by_cases hi : i = 0 <;> simp [hi])

theorem Dt_fix (α : Kˣ) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0) :
    act (Dt m K α) w = w := by
  funext k
  rw [act_Dt_apply]
  rcases k with i | i | j
  · by_cases hi : i = 0
    · subst hi; simp [hw.1]
    · simp [daOf, dtS, Function.update_apply, hi]
  · by_cases hi : i = 0
    · subst hi; simp [hw.2]
    · simp [daOf, dtS, Function.update_apply, hi]
  · simp [daOf]

theorem Dt_mem_iso (b c : K) (α : Kˣ) : Dt m K α ∈ Iso (m + 1) K b c :=
  diag_mem_iso b c (dtS m α)

theorem Dt_mul (α β : Kˣ) : Dt m K α * Dt m K β = Dt m K (α * β) := by
  unfold Dt
  rw [← diagGL_mul']
  congr 1
  funext k
  rcases k with i | i | j
  · by_cases hi : i = 0 <;> simp [daOf, dtS, Function.update_apply, hi]
  · by_cases hi : i = 0 <;> simp [daOf, dtS, Function.update_apply, hi, mul_inv, mul_comm]
  · simp [daOf]

/-- Squares of the torus lie in `Ω`. -/
theorem Dt_sq_mem_omega (b c : K) (μ : Kˣ) : Dt m K (μ * μ) ∈ OmegaM (m + 1) K b c := by
  have := diag_sq_mem_omega b c (dtS m μ)
  rw [← Dt_mul]
  unfold Dt
  rw [← diagGL_mul']
  exact this

end CFSG.LeanEval.Ore.OmegaMinus
