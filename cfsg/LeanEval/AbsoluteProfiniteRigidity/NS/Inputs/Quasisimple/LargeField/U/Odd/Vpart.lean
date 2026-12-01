module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Std
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Orbit
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# The vector part of the Heisenberg radicals (node `lfUO-vpart`)

`HasV g v` : `g = u(v,S)` for some `S`; `HasW g w` : `g = l(w,T)`.  The vector part is additive and is
twisted by the standard automorphisms.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g = u(v, S)` for some `S` -/
@[expose] def HasV (hσ : ∀ x, σ (σ x) = x) (g : UO σ ι) (v : ι → F) : Prop :=
  ∃ (S : Matrix ι ι F) (h : S + cj σ S + vvs σ v = 0), g = uU hσ v S h

/-- `g = l(w, T)` for some `T` -/
@[expose] def HasW (hσ : ∀ x, σ (σ x) = x) (g : UO σ ι) (w : ι → F) : Prop :=
  ∃ (T : Matrix ι ι F) (h : T + cj σ T + vvs σ w = 0), g = lU hσ w T h

theorem uU_mul_eq (hσ : ∀ x, σ (σ x) = x) (v v' : ι → F) (S S' : Matrix ι ι F)
    (h : S + cj σ S + vvs σ v = 0) (h' : S' + cj σ S' + vvs σ v' = 0) :
    ∃ h'' : (S + S' - Matrix.vecMulVec v (fun j => σ (v' j))) +
        cj σ (S + S' - Matrix.vecMulVec v (fun j => σ (v' j))) + vvs σ (v + v') = 0,
      uU hσ v S h * uU hσ v' S' h' =
        uU hσ (v + v') (S + S' - Matrix.vecMulVec v (fun j => σ (v' j))) h'' := by
  have h'' : (S + S' - Matrix.vecMulVec v (fun j => σ (v' j))) +
        cj σ (S + S' - Matrix.vecMulVec v (fun j => σ (v' j))) + vvs σ (v + v') = 0 := by
    ext i j
    have a := congrFun (congrFun h i) j
    have b := congrFun (congrFun h' i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, cj_apply, Matrix.zero_apply, vvs,
      Matrix.vecMulVec_apply, Pi.add_apply, map_add, map_sub, map_mul, hσ] at a b ⊢
    linear_combination a + b
  refine ⟨h'', ?_⟩
  apply UO.ext_mat
  rw [UO.mat_mul, uU_mat, uU_mat, uU_mat, uMat_mul]

theorem uU_zero (hσ : ∀ x, σ (σ x) = x) :
    uU hσ (0 : ι → F) 0 (by simp [vvs, cj_zero]) = 1 := by
  apply UO.ext_mat
  rw [uU_mat, UO.mat_one]
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [uMat, colV, rowV, fromBlocks, Matrix.one_apply, Matrix.of_apply]

theorem uU_inv_eq (hσ : ∀ x, σ (σ x) = x) (v : ι → F) (S : Matrix ι ι F)
    (h : S + cj σ S + vvs σ v = 0) :
    ∃ (S' : Matrix ι ι F) (h' : S' + cj σ S' + vvs σ (-v) = 0), (uU hσ v S h)⁻¹ = uU hσ (-v) S' h' := by
  have h' : (-S - vvs σ v) + cj σ (-S - vvs σ v) + vvs σ (-v) = 0 := by
    have e : vvs σ (-v) = vvs σ v := by
      ext i j; simp [vvs, Matrix.vecMulVec_apply]
    rw [e, cj_sub, cj_neg, vvs_cj hσ]
    rw [show -S - vvs σ v + (-cj σ S - vvs σ v) + vvs σ v = -(S + cj σ S + vvs σ v) by abel, h, neg_zero]
  refine ⟨-S - vvs σ v, h', ?_⟩
  rw [inv_eq_iff_mul_eq_one]
  apply UO.ext_mat
  rw [UO.mat_mul, uU_mat, uU_mat, uMat_mul, UO.mat_one]
  have e1 : v + -v = 0 := add_neg_cancel v
  have e2 : S + (-S - vvs σ v) - Matrix.vecMulVec v (fun j => σ ((-v) j)) = 0 := by
    ext i j; simp [vvs, Matrix.vecMulVec_apply]; ring
  rw [e1, e2]
  have := congrArg UO.mat (uU_zero (ι := ι) (F := F) hσ)
  rw [uU_mat, UO.mat_one] at this
  exact this

theorem HasV.mul (hσ : ∀ x, σ (σ x) = x) {g g' : UO σ ι} {v v' : ι → F} (h : HasV hσ g v)
    (h' : HasV hσ g' v') : HasV hσ (g * g') (v + v') := by
  obtain ⟨S, hS, rfl⟩ := h
  obtain ⟨S', hS', rfl⟩ := h'
  obtain ⟨h'', e⟩ := uU_mul_eq hσ v v' S S' hS hS'
  exact ⟨_, h'', e⟩

theorem HasV.inv (hσ : ∀ x, σ (σ x) = x) {g : UO σ ι} {v : ι → F} (h : HasV hσ g v) :
    HasV hσ g⁻¹ (-v) := by
  obtain ⟨S, hS, rfl⟩ := h
  obtain ⟨S', h', e⟩ := uU_inv_eq hσ v S hS
  exact ⟨S', h', e⟩

theorem HasV.one (hσ : ∀ x, σ (σ x) = x) : HasV hσ (1 : UO σ ι) 0 :=
  ⟨0, by simp [vvs, cj_zero], (uU_zero hσ).symm⟩

theorem hasV_prodFin (hσ : ∀ x, σ (σ x) = x) :
    ∀ {L : ℕ} (f : Fin L → UO σ ι) (v : Fin L → ι → F), (∀ k, HasV hσ (f k) (v k)) →
      HasV hσ (prodFin f) (∑ k, v k)
  | 0, f, v, _ => by simpa [prodFin] using HasV.one hσ
  | L + 1, f, v, h => by
    have h1 : prodFin f = f 0 * prodFin (fun k : Fin L => f k.succ) := by
      simp [prodFin, List.ofFn_succ]
    rw [h1, Fin.sum_univ_succ]
    exact (h 0).mul hσ (hasV_prodFin hσ _ _ (fun k => h k.succ))


theorem lU_mul_eq (hσ : ∀ x, σ (σ x) = x) (w w' : ι → F) (T T' : Matrix ι ι F)
    (h : T + cj σ T + vvs σ w = 0) (h' : T' + cj σ T' + vvs σ w' = 0) :
    ∃ h'' : (T + T' - Matrix.vecMulVec w (fun j => σ (w' j))) +
        cj σ (T + T' - Matrix.vecMulVec w (fun j => σ (w' j))) + vvs σ (w + w') = 0,
      lU hσ w T h * lU hσ w' T' h' =
        lU hσ (w + w') (T + T' - Matrix.vecMulVec w (fun j => σ (w' j))) h'' := by
  have h'' : (T + T' - Matrix.vecMulVec w (fun j => σ (w' j))) +
        cj σ (T + T' - Matrix.vecMulVec w (fun j => σ (w' j))) + vvs σ (w + w') = 0 := by
    ext i j
    have a := congrFun (congrFun h i) j
    have b := congrFun (congrFun h' i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, cj_apply, Matrix.zero_apply, vvs,
      Matrix.vecMulVec_apply, Pi.add_apply, map_add, map_sub, map_mul, hσ] at a b ⊢
    linear_combination a + b
  refine ⟨h'', ?_⟩
  apply UO.ext_mat
  rw [UO.mat_mul, lU_mat, lU_mat, lU_mat, lMat_mul]

theorem HasW.mul (hσ : ∀ x, σ (σ x) = x) {g g' : UO σ ι} {w w' : ι → F} (h : HasW hσ g w)
    (h' : HasW hσ g' w') : HasW hσ (g * g') (w + w') := by
  obtain ⟨S, hS, rfl⟩ := h
  obtain ⟨S', hS', rfl⟩ := h'
  obtain ⟨h'', e⟩ := lU_mul_eq hσ w w' S S' hS hS'
  exact ⟨_, h'', e⟩

theorem HasW.inv (hσ : ∀ x, σ (σ x) = x) {g : UO σ ι} {w : ι → F} (h : HasW hσ g w) :
    HasW hσ g⁻¹ (-w) := by
  obtain ⟨S, hS, rfl⟩ := h
  obtain ⟨h', e⟩ := lU_inv hσ w S hS
  exact ⟨_, h', e⟩

theorem HasW.one (hσ : ∀ x, σ (σ x) = x) : HasW hσ (1 : UO σ ι) 0 :=
  ⟨0, by simp [vvs, cj_zero], (lU_zero hσ).symm⟩

theorem hasW_prodFin (hσ : ∀ x, σ (σ x) = x) :
    ∀ {L : ℕ} (f : Fin L → UO σ ι) (v : Fin L → ι → F), (∀ k, HasW hσ (f k) (v k)) →
      HasW hσ (prodFin f) (∑ k, v k)
  | 0, f, v, _ => by simpa [prodFin] using HasW.one hσ
  | L + 1, f, v, h => by
    have h1 : prodFin f = f 0 * prodFin (fun k : Fin L => f k.succ) := by
      simp [prodFin, List.ofFn_succ]
    rw [h1, Fin.sum_univ_succ]
    exact (h 0).mul hσ (hasW_prodFin hσ _ _ (fun k => h k.succ))

end NikolovSegal.Quasisimple.LargeField.UO
