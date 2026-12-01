module

public import LeanEval.Ore.Lie.OmMinus2.Basic
public import LeanEval.Ore.Basic

/-!
# From `[O, O]` over `ZMod 2` to `StatedProj (StatedOmega (StatedQuadMinus n K b c))`, `|K| = 2`
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open CFSG.Open Matrix

/-- The isometry group of `Q` with an explicit carrier. -/
@[expose] def IsoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : Subgroup (GL ι K) where
  carrier := {A | ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro A B hA hB v
    simp only [Set.mem_setOf_eq] at *
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hA, hB]
  inv_mem' := by
    intro A hA v
    simp only [Set.mem_setOf_eq] at *
    have := hA (Matrix.mulVec ((A⁻¹ : GL ι K) : Matrix ι ι K) v)
    rw [Matrix.mulVec_mulVec] at this
    simpa using this.symm

theorem isometryCore_eq_IsoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (Q : (ι → K) → K) : CFSG.MatrixModel.isometryCore Q = IsoGrp Q := by
  unfold CFSG.MatrixModel.isometryCore
  exact le_antisymm ((Subgroup.closure_le _).mpr fun A hA => hA)
    (fun A hA => Subgroup.subset_closure hA)

/-- Transport of matrix groups along a ring isomorphism. -/
@[expose] noncomputable def glMap {ι : Type} [Fintype ι] [DecidableEq ι] {K L : Type} [Field K]
    [Field L] (φ : K ≃+* L) : GL ι K ≃* GL ι L :=
  Units.mapEquiv (φ.mapMatrix (m := ι)).toMulEquiv

theorem glMap_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {K L : Type} [Field K] [Field L]
    (φ : K ≃+* L) (A : GL ι K) (v : ι → K) :
    Matrix.mulVec ((glMap φ A : GL ι L) : Matrix ι ι L) (fun i => φ (v i)) =
      fun i => φ (Matrix.mulVec (A : Matrix ι ι K) v i) := by
  funext i
  simp [glMap, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem map_IsoGrp {ι : Type} [Fintype ι] [DecidableEq ι] {K L : Type} [Field K] [Field L]
    (φ : K ≃+* L) (Q : (ι → K) → K) (Q' : (ι → L) → L)
    (hQ : ∀ v : ι → K, Q' (fun i => φ (v i)) = φ (Q v)) :
    (IsoGrp Q).map (glMap φ).toMonoidHom = IsoGrp Q' := by
  ext x
  rw [Subgroup.mem_map_equiv]
  show (glMap φ).symm x ∈ IsoGrp Q ↔ x ∈ IsoGrp Q'
  obtain ⟨A, rfl⟩ := (glMap φ).surjective x
  rw [MulEquiv.symm_apply_apply]
  show (∀ v, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v) ↔
    ∀ w, Q' (Matrix.mulVec ((glMap φ A : GL ι L) : Matrix ι ι L) w) = Q' w
  constructor
  · intro h w
    have hw : w = fun i => φ ((fun i => φ.symm (w i)) i) := by funext i; simp
    rw [hw, glMap_mulVec, hQ, hQ, h]
  · intro h v
    apply φ.injective
    rw [← hQ, ← hQ, ← glMap_mulVec]
    exact h _

theorem map_StatedOmega {ι : Type} [Fintype ι] [DecidableEq ι] {K L : Type} [Field K] [Field L]
    (φ : K ≃+* L) (Q : (ι → K) → K) (Q' : (ι → L) → L)
    (hQ : ∀ v : ι → K, Q' (fun i => φ (v i)) = φ (Q v)) :
    (StatedOmega Q).map (glMap φ).toMonoidHom = StatedOmega Q' := by
  have e1 : ∀ {F : Type} [Field F] (R : (ι → F) → F), StatedOmega R = ⁅IsoGrp R, IsoGrp R⁆ := by
    intro F _ R
    show ⁅CFSG.MatrixModel.isometryCore R, CFSG.MatrixModel.isometryCore R⁆ = _
    rw [isometryCore_eq_IsoGrp]
  rw [e1, e1, Subgroup.map_commutator, map_IsoGrp φ Q Q' hQ]

end CFSG.LeanEval.Ore.OmM2
