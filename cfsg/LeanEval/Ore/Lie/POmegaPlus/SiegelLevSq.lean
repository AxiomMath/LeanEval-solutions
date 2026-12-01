module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelLev
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# `Lev P ∈ Ω` for `det P` a square (`n ≥ 3`, any field)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

section perm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem swap_conj_diag (a b : ι) (f : ι → K) :
    Equiv.Perm.permMatrix K (Equiv.swap a b) * diagonal f * Equiv.Perm.permMatrix K (Equiv.swap a b) =
      diagonal (f ∘ Equiv.swap a b) := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply, diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b i)]
  · by_cases h : i = j
    · subst h; simp
    · have : Equiv.swap a b (Equiv.swap a b i) ≠ j := by rw [Equiv.swap_apply_self]; exact h
      simp [this, h]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMatrix_swap_sq (a b : ι) :
    Equiv.Perm.permMatrix K (Equiv.swap a b) * Equiv.Perm.permMatrix K (Equiv.swap a b) = 1 := by
  rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]

/-- swap matrix as a unit -/
@[expose] def swapGLS (a b : ι) : GL ι K :=
  ⟨Equiv.Perm.permMatrix K (Equiv.swap a b), Equiv.Perm.permMatrix K (Equiv.swap a b),
    permMatrix_swap_sq a b, permMatrix_swap_sq a b⟩

end perm



section dgl

variable {n : ℕ} {K : Type} [Field K]

theorem dgl_aux1 (i : Fin n) (e : Kˣ) :
    (diagonal fun k : Fin n => if k = i then (e : K) else 1) *
      diagonal (fun k : Fin n => if k = i then ((e⁻¹ : Kˣ) : K) else 1) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext k; by_cases h : k = i <;> simp [h]

theorem dgl_aux2 (i : Fin n) (e : Kˣ) :
    (diagonal fun k : Fin n => if k = i then ((e⁻¹ : Kˣ) : K) else 1) *
      diagonal (fun k : Fin n => if k = i then (e : K) else 1) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext k; by_cases h : k = i <;> simp [h]

/-- `diag(1,…,e,…,1)` (entry `e` at `i`). -/
@[expose] def dGLS (i : Fin n) (e : Kˣ) : GL (Fin n) K :=
  ⟨diagonal fun k => if k = i then (e : K) else 1,
   diagonal fun k => if k = i then ((e⁻¹ : Kˣ) : K) else 1, dgl_aux1 i e, dgl_aux2 i e⟩

theorem dGLS_val (i : Fin n) (e : Kˣ) :
    ((dGLS i e : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal fun k => if k = i then (e : K) else 1 := rfl

theorem dGLS_inv_val (i : Fin n) (e : Kˣ) :
    (((dGLS i e)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      diagonal fun k => if k = i then ((e⁻¹ : Kˣ) : K) else 1 := rfl

end dgl



section claimA

variable {n : ℕ} {K : Type} [Field K]

theorem swapGL_mem_iso (i : Fin n) :
    swapGLS (Sum.inl i) (Sum.inr i) ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  intro v
  show StatedQuadPlus n K ((Equiv.Perm.permMatrix K (Equiv.swap (Sum.inl i) (Sum.inr i))) *ᵥ v) = _
  rw [Matrix.permMatrix_mulVec]
  set w := v ∘ Equiv.swap (Sum.inl i) (Sum.inr i) with hw
  rw [← sum_elim_eta w, ← sum_elim_eta v, quadPlus_elim, quadPlus_elim]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simp [hw, mul_comm]
  · have h1 : (Equiv.swap (Sum.inl i) (Sum.inr i) : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (Sum.inl k) = Sum.inl k :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp)
    have h2 : (Equiv.swap (Sum.inl i) (Sum.inr i) : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (Sum.inr k) = Sum.inr k :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hk])
    simp [hw, h1, h2]

theorem levGL_dGLS_val (i : Fin n) (e : Kˣ) :
    ((levGL (dGLS i e) : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      diagonal (Sum.elim (fun k => if k = i then ((e⁻¹ : Kˣ) : K) else 1)
        (fun k => if k = i then (e : K) else 1)) := by
  rw [levGL_val, dGLS_inv_val, dGLS_val, diagonal_transpose, fromBlocks_diagonal]

theorem swap_conj_levGL_dGL (i : Fin n) (e : Kˣ) :
    swapGLS (Sum.inl i) (Sum.inr i) * levGL (dGLS i e) * (swapGLS (Sum.inl i) (Sum.inr i))⁻¹ =
      (levGL (dGLS i e))⁻¹ := by
  have hinv : ((swapGLS (Sum.inl i) (Sum.inr i))⁻¹ : GL (Fin n ⊕ Fin n) K) =
      swapGLS (Sum.inl i) (Sum.inr i) := rfl
  rw [hinv, levGL_inv]
  ext1
  have h1 : ((levGL (dGLS i e)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      diagonal (Sum.elim (fun k => if k = i then (e : K) else 1)
        (fun k => if k = i then ((e⁻¹ : Kˣ) : K) else 1)) := by
    rw [levGL_val, inv_inv, dGLS_val, dGLS_inv_val, diagonal_transpose, fromBlocks_diagonal]
  rw [Units.val_mul, Units.val_mul, levGL_dGLS_val, h1]
  show Equiv.Perm.permMatrix K _ * _ * Equiv.Perm.permMatrix K _ = _
  rw [swap_conj_diag]
  congr 1
  funext x
  cases x with
  | inl k =>
    by_cases hk : k = i
    · subst hk; simp
    · have h1 : (Equiv.swap (Sum.inl i) (Sum.inr i) : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (Sum.inl k) = Sum.inl k :=
        Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp)
      simp [h1, hk]
  | inr k =>
    by_cases hk : k = i
    · subst hk; simp
    · have h2 : (Equiv.swap (Sum.inl i) (Sum.inr i) : Fin n ⊕ Fin n → Fin n ⊕ Fin n) (Sum.inr k) = Sum.inr k :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hk])
      simp [h2, hk]

/-- `Lev(d_i(e))²` lies in `Ω`: `τ` inverts `Lev(d_i(e))`. -/
theorem levGL_dGL_sq_mem (i : Fin n) (e : Kˣ) :
    levGL (dGLS i e) * levGL (dGLS i e) ∈ StatedOmega (StatedQuadPlus n K) := by
  have hX := isoGrp_levGL (dGLS i e)
  have hτ := swapGL_mem_iso (K := K) i
  have hc := Subgroup.commutator_mem_commutator hτ hX
  rw [commutatorElement_def, swap_conj_levGL_dGL] at hc
  have : (levGL (dGLS i e))⁻¹ * (levGL (dGLS i e))⁻¹ ∈ StatedOmega (StatedQuadPlus n K) := by
    rw [statedOmega_eq]; exact hc
  have h2 := (StatedOmega (StatedQuadPlus n K)).inv_mem this
  simpa [_root_.mul_inv_rev] using h2

end claimA



section sl

variable {n : ℕ} {K : Type} [Field K]

theorem swap_dGLS (i j : Fin n) (hij : i ≠ j) (e : Kˣ) :
    swapGLS i j * dGLS i e * (swapGLS i j)⁻¹ = dGLS j e := by
  have hinv : ((swapGLS i j)⁻¹ : GL (Fin n) K) = swapGLS i j := rfl
  rw [hinv]
  ext1
  rw [Units.val_mul, Units.val_mul, dGLS_val, dGLS_val]
  show Equiv.Perm.permMatrix K _ * _ * Equiv.Perm.permMatrix K _ = _
  rw [swap_conj_diag]
  congr 1
  funext k
  by_cases hk : k = j
  · rw [hk, Function.comp_apply, Equiv.swap_apply_right]; simp [hij]
  · by_cases hki : k = i
    · rw [hki, Function.comp_apply, Equiv.swap_apply_left]; simp [hij, hij.symm]
    · have : (Equiv.swap i j) k = k := Equiv.swap_apply_of_ne_of_ne hki hk
      simp [this, hk, hki]

theorem levGL_diag2n_mem (hn : 3 ≤ n) (i j : Fin n) (hij : i ≠ j) (c : K) (hc : c ≠ 0) :
    levGL (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.diag2n hij c hc)) ∈
      StatedOmega (StatedQuadPlus n K) := by
  let ec : Kˣ := Units.mk0 c hc
  have hGL : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.diag2n hij c hc) =
      dGLS i ec * (dGLS j ec)⁻¹ := by
    ext1
    rw [Units.val_mul, dGLS_val, dGLS_inv_val, diagonal_mul_diagonal]
    show (Matrix.SpecialLinearGroup.diag2n hij c hc : Matrix (Fin n) (Fin n) K) = _
    rw [Matrix.SpecialLinearGroup.diag2n_coe]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [hij, ec]
    · by_cases hkj : k = j
      · subst hkj; simp [hk, ec]
      · simp [hk, hkj]
  have hcomm : dGLS i ec * (dGLS j ec)⁻¹ =
      dGLS i ec * swapGLS i j * (dGLS i ec)⁻¹ * (swapGLS i j)⁻¹ := by
    rw [← swap_dGLS i j hij ec]; group
  rw [hGL, hcomm]
  have := Subgroup.commutator_mem_commutator (isoGrp_levGL (dGLS i ec)) (isoGrp_levGL (swapGLS i j))
  rw [commutatorElement_def, levGL_inv, levGL_inv, ← levGL_mul, ← levGL_mul, ← levGL_mul] at this
  rw [statedOmega_eq]
  exact this

theorem levGL_sl_mem (hn : 3 ≤ n) (S : Matrix.SpecialLinearGroup (Fin n) K) :
    levGL (Matrix.SpecialLinearGroup.toGL S) ∈ StatedOmega (StatedQuadPlus n K) := by
  haveI : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
    (fun S => levGL (Matrix.SpecialLinearGroup.toGL S) ∈ StatedOmega (StatedQuadPlus n K)) S ?_ ?_ ?_
  · intro i j hij c hc
    exact levGL_diag2n_mem hn i j hij c hc
  · intro i j hij a
    have : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij a) =
        tvGL i j hij a := Units.ext rfl
    simp only [this]
    exact levGL_tv_mem_omega hn i j hij a
  · intro A B hA hB
    simp only [map_mul, levGL_mul]
    exact (StatedOmega (StatedQuadPlus n K)).mul_mem hA hB

/-- **`Lev P ∈ Ω` for `det P` a square** (`n ≥ 3`, any field). -/
theorem levGL_mem_omega_of_sq (hn : 3 ≤ n) (P : GL (Fin n) K)
    (hP : IsSquare (P : Matrix (Fin n) (Fin n) K).det) :
    levGL P ∈ StatedOmega (StatedQuadPlus n K) := by
  obtain ⟨e, he⟩ := hP
  have hdet : (P : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
  have he0 : e ≠ 0 := by rintro rfl; exact hdet (by simp [he])
  let eu : Kˣ := Units.mk0 e he0
  let i0 : Fin n := ⟨0, by omega⟩
  set d := dGLS i0 eu with hd
  let M : GL (Fin n) K := P * (d⁻¹ * d⁻¹)
  have hMdet : (M : Matrix (Fin n) (Fin n) K).det = 1 := by
    have h1 : ((d⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = (e : K)⁻¹ := by
      rw [hd, dGLS_inv_val, det_diagonal]
      rw [Finset.prod_eq_single i0]
      · simp [eu]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [M, Units.val_mul, det_mul, h1, he]
    field_simp
  let S : Matrix.SpecialLinearGroup (Fin n) K := ⟨(M : Matrix (Fin n) (Fin n) K), hMdet⟩
  have hS : Matrix.SpecialLinearGroup.toGL S = M := Units.ext rfl
  have h1 := levGL_sl_mem hn S
  rw [hS] at h1
  have h2 := levGL_dGL_sq_mem (K := K) i0 eu
  have : levGL P = levGL M * (levGL d * levGL d) := by
    have hMd : M * (d * d) = P := by simp only [M]; group
    rw [← levGL_mul, ← levGL_mul, hMd]
  rw [this]
  exact (StatedOmega (StatedQuadPlus n K)).mul_mem h1 h2

end sl

end CFSG.LeanEval.Ore
