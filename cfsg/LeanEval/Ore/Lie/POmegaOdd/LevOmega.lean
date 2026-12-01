module

public import LeanEval.Ore.Lie.POmegaOdd.Lev
public import LeanEval.Ore.Lie.POmegaOdd.Swap
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# `Lev(s) ∈ Ω` when `det s` is a square
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- The diagonal element of `GL` with entry `τ` at `i` and `1` elsewhere. -/
@[expose] def dGL (i : Fin n) (τ : Kˣ) : GL (Fin n) K :=
  ⟨diagonal (Function.update 1 i (τ : K)), diagonal (Function.update 1 i ((τ⁻¹ : Kˣ) : K)), by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst h
      by_cases ha : a = i <;> simp [Function.update, ha]
    · simp [h],
   by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst h
      by_cases ha : a = i <;> simp [Function.update, ha]
    · simp [h]⟩

/-- Elements of `GL_n` whose Levi image lies in `Ω`. -/
@[expose] noncomputable def levOmega (n : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  (StatedOmega (StatedQuadOdd n K)).comap levHom

theorem comm_mem_levOmega (A B : GL (Fin n) K) : A * B * A⁻¹ * B⁻¹ ∈ levOmega n K := by
  show levHom (A * B * A⁻¹ * B⁻¹) ∈ StatedOmega (StatedQuadOdd n K)
  have e : levHom (A * B * A⁻¹ * B⁻¹) = lev A * lev B * (lev A)⁻¹ * (lev B)⁻¹ := by
    simp only [map_mul, map_inv]; rfl
  rw [e, statedOmega_eq_IsoGrp]
  have := Subgroup.commutator_mem_commutator (lev_mem_iso A) (lev_mem_iso B)
  simpa [commutatorElement_def] using this

theorem dGL_val (i : Fin n) (τ : Kˣ) :
    ((dGL i τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = diagonal (Function.update 1 i (τ : K)) := rfl

theorem dGL_inv_val (i : Fin n) (τ : Kˣ) :
    (((dGL i τ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      diagonal (Function.update 1 i ((τ⁻¹ : Kˣ) : K)) := rfl

theorem dGL_conj_single {i j : Fin n} (hij : i ≠ j) (τ : Kˣ) (c : K) :
    (diagonal (Function.update 1 i (τ : K)) : Matrix (Fin n) (Fin n) K) * (1 + Matrix.single i j c) *
      diagonal (Function.update 1 i ((τ⁻¹ : Kˣ) : K)) = 1 + Matrix.single i j ((τ : K) * c) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Function.update_apply,
    Pi.one_apply]
  have hji : j ≠ i := hij.symm
  by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hab : a = b <;>
    (try have ha' : ¬ i = a := fun h => ha h.symm) <;> simp_all [Units.mul_inv, mul_comm]

theorem comm_dGL_transvection {i j : Fin n} (hij : i ≠ j) (τ : Kˣ) (c : K) :
    dGL i τ * (Matrix.SpecialLinearGroup.transvection hij c).toGL * (dGL i τ)⁻¹ *
      (Matrix.SpecialLinearGroup.transvection hij c).toGL⁻¹ =
    (Matrix.SpecialLinearGroup.transvection hij (((τ : K) - 1) * c)).toGL := by
  rw [← map_inv, Matrix.SpecialLinearGroup.transvection_inv]
  apply Units.ext
  have hT : ∀ b : K, (((Matrix.SpecialLinearGroup.transvection hij b).toGL : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 + Matrix.single i j b := fun b => rfl
  simp only [Units.val_mul, hT]
  rw [dGL_val, dGL_inv_val, dGL_conj_single hij]
  have h0 : ∀ x y : K, (Matrix.single i j x : Matrix (Fin n) (Fin n) K) * Matrix.single i j y = 0 :=
    fun x y => Matrix.single_mul_single_of_ne x i j i hij.symm y
  simp only [add_mul, mul_add, one_mul, mul_one, h0, add_zero]
  ext a b
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp_all <;> ring

/-- the permutation matrix of the transposition `(i j)`. -/
@[expose] def swapM (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if Equiv.swap i j a = b then 1 else 0

theorem swapM_mul_self (i j : Fin n) : (swapM i j : Matrix (Fin n) (Fin n) K) * swapM i j = 1 := by
  ext a b
  simp [swapM, Matrix.mul_apply, Matrix.one_apply, Equiv.swap_apply_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j a) (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp [Equiv.swap_apply_self]

theorem swapM_conj_diagonal (i j : Fin n) (d : Fin n → K) :
    (swapM i j : Matrix (Fin n) (Fin n) K) * diagonal d * swapM i j =
      diagonal (fun a => d (Equiv.swap i j a)) := by
  ext a b
  simp [swapM, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j a) (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp [Equiv.swap_apply_self]

/-- the transposition as an element of `GL`. -/
@[expose] def swapGL (i j : Fin n) : GL (Fin n) K :=
  ⟨swapM i j, swapM i j, swapM_mul_self i j, swapM_mul_self i j⟩

theorem swapGL_conj_dGL (i j : Fin n) (b : Kˣ) :
    swapGL i j * dGL i b * (swapGL i j)⁻¹ = (dGL j b : GL (Fin n) K) := by
  apply Units.ext
  show swapM i j * diagonal (Function.update 1 i (b : K)) * swapM i j = diagonal (Function.update 1 j (b : K))
  rw [swapM_conj_diagonal]
  congr 1
  funext a
  by_cases hij : i = j
  · subst hij; rw [Equiv.swap_self]; rfl
  by_cases hai : a = i
  · subst hai; simp [Equiv.swap_apply_left, Function.update, hij, Ne.symm hij]
  by_cases haj : a = j
  · subst haj; simp [Equiv.swap_apply_right, Function.update, hij, Ne.symm hij]
  · simp [Equiv.swap_apply_of_ne_of_ne hai haj, Function.update, hai, haj]

theorem diag2n_mem_levOmega {i j : Fin n} (hij : i ≠ j) (a : K) (ha : a ≠ 0) :
    (Matrix.SpecialLinearGroup.diag2n hij a ha).toGL ∈ levOmega n K := by
  set b : Kˣ := (Units.mk0 a ha)⁻¹ with hb
  have h := comm_mem_levOmega (swapGL i j) (dGL i b)
  rw [swapGL_conj_dGL] at h
  convert h using 1
  apply Units.ext
  show (Matrix.SpecialLinearGroup.diag2n hij a ha : Matrix (Fin n) (Fin n) K) =
    diagonal (Function.update 1 j (b : K)) * diagonal (Function.update 1 i ((b⁻¹ : Kˣ) : K))
  rw [Matrix.SpecialLinearGroup.diag2n_coe, diagonal_mul_diagonal]
  congr 1
  funext k
  have hbv : ((b : Kˣ) : K) = a⁻¹ := by simp [hb]
  by_cases hk : k = i
  · subst hk; simp [Function.update, hij, hbv]
  · by_cases hk' : k = j
    · subst hk'; simp [Function.update, hk, hbv]
    · simp [Function.update, hk, hk']

theorem transvection_mem_levOmega (h2 : (2 : K) ≠ 0) {i j : Fin n} (hij : i ≠ j) (a : K) :
    (Matrix.SpecialLinearGroup.transvection hij a).toGL ∈ levOmega n K := by
  have h := comm_mem_levOmega (dGL i (-1)) (Matrix.SpecialLinearGroup.transvection hij (-a / 2)).toGL
  rw [comm_dGL_transvection] at h
  have : (((-1 : Kˣ) : K) - 1) * (-a / 2) = a := by
    simp only [Units.val_neg, Units.val_one]
    field_simp
    ring
  rwa [this] at h

theorem sl_mem_levOmega (h2 : (2 : K) ≠ 0) (hn : 2 ≤ n) (M : Matrix.SpecialLinearGroup (Fin n) K) :
    M.toGL ∈ levOmega n K := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun M => M.toGL ∈ levOmega n K) M
    (fun i j hij c hc => diag2n_mem_levOmega hij c hc)
    (fun i j hij a => transvection_mem_levOmega h2 hij a) ?_
  intro A B hA hB
  rw [map_mul]
  exact Subgroup.mul_mem _ hA hB

theorem lev_dGL (i : Fin n) (τ : Kˣ) : lev (dGL i τ : GL (Fin n) K) = hOdd (Function.update 1 i τ) := by
  apply Units.ext
  show levMat (diagonal (Function.update 1 i (τ : K)))
      ((diagonal (Function.update 1 i ((τ⁻¹ : Kˣ) : K)) : Matrix (Fin n) (Fin n) K)ᵀ) = diagonal (wOdd (Function.update 1 i τ))
  rw [Matrix.diagonal_transpose]
  ext a b
  rcases a with a | a | ⟨⟩ <;> rcases b with b | b | ⟨⟩ <;>
    simp [levMat, wOdd, Matrix.diagonal_apply, Function.update_apply] <;>
    (by_cases hab : a = b <;> by_cases hai : a = i <;> simp [hab, hai] <;> split_ifs <;> simp_all)

theorem det_dGL (i : Fin n) (τ : Kˣ) : ((dGL i τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = τ := by
  rw [dGL_val, Matrix.det_diagonal]
  simp [Function.update_apply, Finset.prod_ite_eq']

theorem lev_mem_omega' [Finite K] (h2 : (2 : K) ≠ 0) (hn : 2 ≤ n) (s : GL (Fin n) K)
    (hs : IsSquare ((s : Matrix (Fin n) (Fin n) K).det)) : s ∈ levOmega n K := by
  obtain ⟨t, ht⟩ := hs
  have hdet : (s : Matrix (Fin n) (Fin n) K).det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (s : Matrix (Fin n) (Fin n) K)).1 s.isUnit)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hdet ht
  haveI : NeZero n := ⟨by omega⟩
  set u : Fin n → Kˣ := Function.update 1 ⟨0, by omega⟩ (Units.mk0 t ht0) with hu
  set τ : Kˣ := Units.mk0 t ht0 * Units.mk0 t ht0 with hτ
  have hD : dGL (⟨0, by omega⟩ : Fin n) τ ∈ levOmega n K := by
    show lev (dGL (⟨0, by omega⟩ : Fin n) τ : GL (Fin n) K) ∈ StatedOmega (StatedQuadOdd n K)
    rw [lev_dGL, statedOmega_eq_IsoGrp]
    have : (Function.update 1 (⟨0, by omega⟩ : Fin n) τ : Fin n → Kˣ) = u * u := by
      funext k
      simp only [hu, hτ, Function.update_apply, Pi.mul_apply, Pi.one_apply]
      split_ifs <;> simp
    rw [this]
    exact hOdd_sq_mem_omega u
  have hSL : s * (dGL (⟨0, by omega⟩ : Fin n) τ)⁻¹ ∈ levOmega n K := by
    have hd1 : ((s * (dGL (⟨0, by omega⟩ : Fin n) τ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [Units.val_mul, Matrix.det_mul, ht, dGL_inv_val, Matrix.det_diagonal]
      simp [Function.update_apply, Finset.prod_ite_eq', hτ]
      field_simp
    have := sl_mem_levOmega h2 hn ⟨_, hd1⟩
    have e : s * (dGL (⟨0, by omega⟩ : Fin n) τ)⁻¹ = Matrix.SpecialLinearGroup.toGL ⟨_, hd1⟩ := Units.ext rfl
    rw [e]; exact this
  have := Subgroup.mul_mem _ hSL hD
  simpa using this

end CFSG.LeanEval.Ore
