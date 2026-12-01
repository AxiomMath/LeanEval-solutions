module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Basic
public import CFSG.Open.StatedDefs

/-!
# Commutator width of the orthogonal groups: the model (node `wOm-setup`)

All three corpus models `StatedQuadOdd / StatedQuadPlus / StatedQuadMinus` are of the form
`Q(x, z, y) = x ⬝ y + z ⬝ M₀ z` on `K^m × K^κ × K^m` with `κ` nonempty and `M₀ + M₀ᵀ` invertible
(`κ = Unit, M₀ = (1)` for `Ω_{2m+1}`, `κ = Fin 2, M₀ = [[1,b],[0,c]]` for `Ω⁻_{2m+2}`,
`κ = Fin 2, M₀ = [[0,1],[0,0]]` for `Ω⁺_{2m+2}`, which is `m+1` hyperbolic pairs split as `m` + 1).
The nonempty `V₀ = K^κ` is what removes the Dickson parity obstruction of the Siegel Bruhat
decomposition.  Index type `(Fin m ⊕ κ) ⊕ Fin m` = `(X ⊕ V₀) ⊕ Y`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open

variable {K : Type} [Field K]

/-- Index type `(X ⊕ V₀) ⊕ Y`. -/
abbrev OI (m : ℕ) (κ : Type) := (Fin m ⊕ κ) ⊕ Fin m

variable {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `X`-coordinates. -/
@[expose] def vx (v : OI m κ → K) : Fin m → K := fun i => v (.inl (.inl i))
/-- `V₀`-coordinates. -/
@[expose] def vz (v : OI m κ → K) : κ → K := fun k => v (.inl (.inr k))
/-- `Y`-coordinates. -/
@[expose] def vy (v : OI m κ → K) : Fin m → K := fun i => v (.inr i)

/-- The quadratic form `x ⬝ y + z ⬝ M₀ z`. -/
@[expose] def Qf (M₀ : Matrix κ κ K) (v : OI m κ → K) : K :=
  vx v ⬝ᵥ vy v + vz v ⬝ᵥ (M₀ *ᵥ vz v)

/-- Its polar form. -/
@[expose] def Pf (M₀ : Matrix κ κ K) (v w : OI m κ → K) : K :=
  vx v ⬝ᵥ vy w + vx w ⬝ᵥ vy v + vz v ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz w)

/-- The isometry group, as a subgroup of `GL`. -/
@[expose] def OG (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) where
  carrier := {A | ∀ v, Qf M₀ ((A : Matrix (OI m κ) (OI m κ) K) *ᵥ v) = Qf M₀ v}
  mul_mem' := by
    intro A B hA hB v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  one_mem' := by
    intro v
    simp
  inv_mem' := by
    intro A hA v
    have h := hA (((A⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ v)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
    exact h.symm

@[simp] theorem vx_add (v w : OI m κ → K) : vx (v + w) = vx v + vx w := rfl
@[simp] theorem vy_add (v w : OI m κ → K) : vy (v + w) = vy v + vy w := rfl
@[simp] theorem vz_add (v w : OI m κ → K) : vz (v + w) = vz v + vz w := rfl

theorem Qf_add (M₀ : Matrix κ κ K) (v w : OI m κ → K) :
    Qf M₀ (v + w) = Qf M₀ v + Qf M₀ w + Pf M₀ v w := by
  have h : vz v ⬝ᵥ (M₀ᵀ *ᵥ vz w) = vz w ⬝ᵥ (M₀ *ᵥ vz v) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  simp only [Qf, Pf, vx_add, vy_add, vz_add, dotProduct_add, add_dotProduct, Matrix.mulVec_add,
    Matrix.add_mulVec]
  rw [h, dotProduct_comm (vz w) (M₀ *ᵥ vz v)] at *
  ring

theorem mem_OG {M₀ : Matrix κ κ K} {A : GL (OI m κ) K} :
    A ∈ OG m M₀ ↔ ∀ v, Qf M₀ ((A : Matrix (OI m κ) (OI m κ) K) *ᵥ v) = Qf M₀ v :=
  Iff.rfl

/-- The group `Ω`: the derived subgroup of the isometry group. -/
@[expose] def OmG (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) := ⁅OG m M₀, OG m M₀⁆

theorem OmG_le_OG (M₀ : Matrix κ κ K) : OmG m M₀ ≤ OG m M₀ := Subgroup.commutator_le_self _

/-- The big (non-symmetric) matrix with `v ⬝ᵥ bigM *ᵥ v = Qf M₀ v`. -/
@[expose] def bigM (m : ℕ) (M₀ : Matrix κ κ K) : Matrix (OI m κ) (OI m κ) K :=
  Matrix.of fun r c => match r, c with
    | .inl (.inl i), .inr j => if i = j then 1 else 0
    | .inl (.inr k), .inl (.inr l) => M₀ k l
    | _, _ => 0

/-- `Qf` as a bundled quadratic form. -/
@[expose] noncomputable def Qform (m : ℕ) (M₀ : Matrix κ κ K) : QuadraticForm K (OI m κ → K) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' K (bigM m M₀))

theorem Qform_apply (M₀ : Matrix κ κ K) (v : OI m κ → K) : Qform m M₀ v = Qf M₀ v := by
  have h : Qform m M₀ v = v ⬝ᵥ (bigM m M₀ *ᵥ v) := by
    simp [Qform, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  rw [h]
  simp only [Qf, bigM, dotProduct, mulVec, Fintype.sum_sum_type, vx, vy, vz]
  simp [Matrix.of_apply, Finset.mul_sum]
  done

end NikolovSegal.Quasisimple.Width.Om
