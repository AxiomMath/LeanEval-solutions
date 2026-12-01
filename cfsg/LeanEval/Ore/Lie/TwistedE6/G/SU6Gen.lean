module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Rep

/-!
# Elementary matrices under `φ₆` (the `SU₆` embedding)

`N6 (1 + c E_{ij}) = 1 + c · B_{ij}` with `B_{ij}` an integer matrix (the derivative of the
representation), computed through `Bint`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups

/-- the integer elementary matrix `E_{ij}` -/
@[expose] def Eint (i j : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun x y => if x = i ∧ y = j then 1 else 0

/-- the sign diagonal over `ℤ` -/
@[expose] def Dz : Matrix (Fin 6) (Fin 6) ℤ := Matrix.diagonal fun r => (-1 : ℤ) ^ (r : ℕ)

/-- derivative of the dual representation at `E` -/
@[expose] def dD (E : Matrix (Fin 6) (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ := -(Dz * Eᵀ * Dz)

/-- derivative of `Λ²` at `E` -/
@[expose] def dW {R : Type*} [CommRing R] (E : Matrix (Fin 6) (Fin 6) R) : Matrix (Fin 15) (Fin 15) R :=
  Matrix.of fun a b =>
    (if (wpair a).1 = (wpair b).1 then E (wpair a).2 (wpair b).2 else 0) +
    (if (wpair a).2 = (wpair b).2 then E (wpair a).1 (wpair b).1 else 0) -
    ((if (wpair a).1 = (wpair b).2 then E (wpair a).2 (wpair b).1 else 0) +
     (if (wpair a).2 = (wpair b).1 then E (wpair a).1 (wpair b).2 else 0))

/-- the derivative of the representation at `E`, in the weight basis -/
@[expose] noncomputable def Bint (E : Matrix (Fin 6) (Fin 6) ℤ) :
    Matrix (Fin e6Data.d) (Fin e6Data.d) ℤ :=
  (Matrix.fromBlocks (dD E) 0 0 (Matrix.fromBlocks (dW E) 0 0 (dD E))).submatrix su6E su6E

theorem wedge_Eint : ∀ i j : Fin 6, wedgeM (Eint i j) = 0 := by
  unfold wedgeM Eint; decide +kernel

variable {k : Type*} [Field k]

theorem map_wedgeM (g : Matrix (Fin 6) (Fin 6) ℤ) :
    (wedgeM g).map (Int.castRingHom k) = wedgeM (g.map (Int.castRingHom k)) := by
  ext a b; simp [wedgeM]

/-- the elementary matrix `1 + c E_{ij}` in `SL₆` -/
@[expose] def tv6 (i j : Fin 6) (h : i ≠ j) (c : k) : SL(6, k) :=
  Matrix.SpecialLinearGroup.transvection h c

theorem coe_tv6 (i j : Fin 6) (h : i ≠ j) (c : k) :
    ((tv6 i j h c : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = 1 + Matrix.single i j c := rfl

theorem tv6_inv (i j : Fin 6) (h : i ≠ j) (c : k) : (tv6 i j h c)⁻¹ = tv6 i j h (-c) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_tv6, Matrix.SpecialLinearGroup.coe_one]
  have h0 : Matrix.single i j c * Matrix.single i j (-c) = (0 : Matrix (Fin 6) (Fin 6) k) := by
    classical exact Matrix.single_mul_single_of_ne c i j i h.symm (-c)
  have h1 : Matrix.single i j (-c) + Matrix.single i j c = (0 : Matrix (Fin 6) (Fin 6) k) := by
    rw [← Matrix.single_add]; simp
  calc (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c))
      = 1 + (Matrix.single i j c + Matrix.single i j (-c)) + Matrix.single i j c *
          Matrix.single i j (-c) := by noncomm_ring
    _ = 1 := by rw [h0, add_comm (Matrix.single i j c), h1]; simp

theorem single_eq_map (i j : Fin 6) (c : k) :
    (Matrix.single i j c : Matrix (Fin 6) (Fin 6) k) = c • (Eint i j).map (Int.castRingHom k) := by
  ext x y
  by_cases h : x = i ∧ y = j
  · obtain ⟨rfl, rfl⟩ := h; simp [Eint]
  · simp only [Eint, Matrix.single_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]; simp

theorem map_dW (E : Matrix (Fin 6) (Fin 6) ℤ) :
    (dW E).map (Int.castRingHom k) = dW (E.map (Int.castRingHom k)) := by
  ext a b; simp only [dW, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem wedge_one_add (E : Matrix (Fin 6) (Fin 6) k) (c : k) :
    wedgeM (1 + c • E) = wedgeM 1 + c • dW E + c ^ 2 • wedgeM E := by
  ext a b
  simp only [wedgeM, dW, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> first | ring1 | (simp <;> ring1)

theorem wedge_tv6 (i j : Fin 6) (h : i ≠ j) (c : k) :
    wedgeM ((tv6 i j h c : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) =
      1 + c • (dW (Eint i j)).map (Int.castRingHom k) := by
  rw [coe_tv6, single_eq_map, wedge_one_add, map_dW, ← map_wedgeM, wedge_Eint, wedgeM_one]
  simp [Matrix.map_zero]

theorem dualM_tv6 (i j : Fin 6) (h : i ≠ j) (c : k) :
    dualM k (tv6 i j h c) = 1 + c • (dD (Eint i j)).map (Int.castRingHom k) := by
  have hDm := Dm_mul_self k
  show Dm k * (((tv6 i j h c)⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k)ᵀ * Dm k = _
  rw [tv6_inv, coe_tv6, Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hDm, single_eq_map, Matrix.transpose_smul]
  congr 1
  ext x y
  simp [dD, Dz, Dm, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Eint]
  ring

end CFSG.LeanEval.Ore.TwistedE6Core
