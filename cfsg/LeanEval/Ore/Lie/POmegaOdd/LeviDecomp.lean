module

public import LeanEval.Ore.Lie.POmegaOdd.Parabolic
public import LeanEval.Ore.Lie.POmegaOdd.Swap
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# `u⁺ = Lev(U) · q⁺` for the Borel radical `u⁺ ∈ U` (and the lower analogue)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- the `E × E` block of `u`. -/
@[expose] def ublk (u : GL (Ix n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => (u : Matrix (Ix n) (Ix n) K) (.inl i) (.inl j)

section Up

variable [Finite K] {u : GL (Ix n) K}
  (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n))

include hu

theorem up_diag (a : Ix n) : (u : Matrix (Ix n) (Ix n) K) a a = 1 := hu.1.1 a

theorem up_zero (a b : Ix n) (h : posOdd n b < posOdd n a) : (u : Matrix (Ix n) (Ix n) K) a b = 0 :=
  hu.1.2 a b h

theorem up_colE (a : Ix n) (j : Fin n) (ha : ∀ i, a ≠ .inl i) :
    (u : Matrix (Ix n) (Ix n) K) a (.inl j) = 0 := by
  apply up_zero hu
  rcases a with i | i | ⟨⟩
  · exact absurd rfl (ha i)
  · simp only [posOdd]; have := i.isLt; have := j.isLt; omega
  · simp only [posOdd]; have := j.isLt; omega

theorem up_rowF (m : Fin n) (b : Ix n) (hb : ∀ i, b ≠ .inr (.inl i)) :
    (u : Matrix (Ix n) (Ix n) K) (.inr (.inl m)) b = 0 := by
  apply up_zero hu
  rcases b with i | i | ⟨⟩
  · simp only [posOdd]; have := i.isLt; have := m.isLt; omega
  · exact absurd rfl (hb i)
  · simp only [posOdd]; have := m.isLt; omega

theorem up_pair (i j : Fin n) :
    ∑ k, (u : Matrix (Ix n) (Ix n) K) (.inl k) (.inl i) * (u : Matrix (Ix n) (Ix n) K) (.inr (.inl k)) (.inr (.inl j))
      = if i = j then 1 else 0 := by
  have h := Bf_act_of_mem hu.2 (Pi.single (.inl i) 1 : Ix n → K) (Pi.single (.inr (.inl j)) 1)
  have hv : ∀ a, act u (Pi.single (.inl i) 1 : Ix n → K) a = (u : Matrix (Ix n) (Ix n) K) a (.inl i) :=
    fun a => (entry_eq_act n u a _).symm
  have hw : ∀ a, act u (Pi.single (.inr (.inl j)) 1 : Ix n → K) a =
      (u : Matrix (Ix n) (Ix n) K) a (.inr (.inl j)) := fun a => (entry_eq_act n u a _).symm
  have h1 : ∀ k : Fin n, (u : Matrix (Ix n) (Ix n) K) (.inr (.inl k)) (.inl i) = 0 :=
    fun k => up_colE hu _ i (by simp)
  have h2 : (u : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inl i) = 0 := up_colE hu _ i (by simp)
  have hL : Bf (act u (Pi.single (.inl i) 1 : Ix n → K)) (act u (Pi.single (.inr (.inl j)) 1 : Ix n → K)) =
      ∑ k, (u : Matrix (Ix n) (Ix n) K) (.inl k) (.inl i) *
        (u : Matrix (Ix n) (Ix n) K) (.inr (.inl k)) (.inr (.inl j)) := by
    unfold Bf
    simp only [hv, hw, h1, h2, zero_mul, add_zero, mul_zero]
  have hR : Bf (Pi.single (.inl i) 1 : Ix n → K) (Pi.single (.inr (.inl j)) 1) = if i = j then 1 else 0 := by
    simp [Bf, Pi.single_apply, eq_comm]
  rw [← hL, h, hR]

end Up

section Up2

variable [Finite K] {u : GL (Ix n) K}
  (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n))

include hu

theorem ublk_tri : (ublk u : Matrix (Fin n) (Fin n) K).BlockTriangular id := by
  intro i j hij
  apply up_zero hu
  simp only [posOdd]; exact_mod_cast hij

theorem ublk_det : (ublk u : Matrix (Fin n) (Fin n) K).det = 1 := by
  rw [Matrix.det_of_upperTriangular (ublk_tri hu)]
  exact Finset.prod_eq_one fun i _ => up_diag hu _

end Up2

theorem act_lev_f (A : GL (Fin n) K) (w : Ix n → K) (i : Fin n) :
    act (lev A) w (.inr (.inl i)) =
      ∑ j, ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ i j * w (.inr (.inl j)) := by
  simp [act, Matrix.mulVec, dotProduct, lev_val, levMat, Fintype.sum_sum_type]

theorem act_lev_z (A : GL (Fin n) K) (w : Ix n → K) :
    act (lev A) w (.inr (.inr ())) = w (.inr (.inr ())) := by
  simp [act, Matrix.mulVec, dotProduct, lev_val, levMat, Fintype.sum_sum_type]

theorem act_lev_e (A : GL (Fin n) K) (w : Ix n → K) (i : Fin n) :
    act (lev A) w (.inl i) = ∑ j, (A : Matrix (Fin n) (Fin n) K) i j * w (.inl j) := by
  simp [act, Matrix.mulVec, dotProduct, lev_val, levMat, Fintype.sum_sum_type]

section Up3

variable [Finite K] {u : GL (Ix n) K}

/-- the `E × E` block of `u ∈ U` as an element of `GL`. -/
@[expose] noncomputable def ugl (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (ublk u) (by rw [ublk_det hu]; exact isUnit_one)

theorem ugl_val (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) :
    ((ugl hu : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = ublk u := rfl

theorem act_u_f (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) (v : Ix n → K) (j : Fin n) :
    act u v (.inr (.inl j)) = ∑ m, (u : Matrix (Ix n) (Ix n) K) (.inr (.inl j)) (.inr (.inl m)) * v (.inr (.inl m)) := by
  simp only [act, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [up_rowF hu]

theorem act_u_E (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) (j : Fin n) :
    act u (Pi.single (.inl j) 1 : Ix n → K) = act (lev (ugl hu)) (Pi.single (.inl j) 1) := by
  funext a
  rw [← entry_eq_act, ← entry_eq_act]
  rcases a with i | i | ⟨⟩
  · simp [lev_val, levMat, ugl_val, ublk]
  · simp [lev_val, levMat, up_colE hu]
  · simp [lev_val, levMat, up_colE hu]

/-- Unit upper / lower triangular elements of `GL_n(K)`. -/
@[expose] def UTn (n : ℕ) (K : Type) [Field K] [Finite K] : Subgroup (GL (Fin n) K) :=
  utGrp (fun i : Fin n => (i : ℤ)) (fun a b h => Fin.ext (by simpa using h))

theorem ugl_mem_UTn (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) : ugl hu ∈ UTn n K := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · exact up_diag hu _
  · apply up_zero hu
    simpa [posOdd] using hab

theorem levi_decomp_up (hu : u ∈ unipOdd (K := K) (posOdd n) (posOdd_injective n)) :
    ∃ U ∈ UTn n K, ∃ q ∈ Qs n K false, u = lev U * q := by
  refine ⟨ugl hu, ugl_mem_UTn hu, (lev (ugl hu))⁻¹ * u, ?_, by simp⟩
  have hinv : (lev (ugl hu))⁻¹ = lev ((ugl hu)⁻¹) := (levHom.map_inv _).symm
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (lev_mem_iso _)) hu.2, ?_, ?_, ?_⟩
  · intro j
    have e : sd n false j = .inl j := by simp [sd]
    rw [e, act_mul, act_u_E hu, act_inv_act]
  · intro v i
    have e : osd n false i = .inr (.inl i) := by simp [osd, sd]
    rw [e, act_mul, hinv, act_lev_f, inv_inv]
    simp only [act_u_f hu]
    simp only [ugl_val, Matrix.transpose_apply, ublk, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m : Fin n, ∑ j, (u : Matrix (Ix n) (Ix n) K) (.inl j) (.inl i) *
        ((u : Matrix (Ix n) (Ix n) K) (.inr (.inl j)) (.inr (.inl m)) * v (.inr (.inl m))) =
        (if i = m then 1 else 0) * v (.inr (.inl m)) := by
      intro m
      rw [← up_pair hu i m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this]
    simp
  · rw [entry_eq_act n _ (.inr (.inr ())) (.inr (.inr ())), act_mul, hinv, act_lev_z, ← entry_eq_act]
    exact up_diag hu _

end Up3

section Low

variable [Finite K] {v : GL (Ix n) K}
  (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a) (fun a b hab => posOdd_injective n (neg_injective hab)))

include hv

theorem low_diag (a : Ix n) : (v : Matrix (Ix n) (Ix n) K) a a = 1 := hv.1.1 a

theorem low_zero (a b : Ix n) (h : posOdd n a < posOdd n b) : (v : Matrix (Ix n) (Ix n) K) a b = 0 :=
  hv.1.2 a b (by simpa using h)

theorem low_colF (a : Ix n) (j : Fin n) (ha : ∀ i, a ≠ .inr (.inl i)) :
    (v : Matrix (Ix n) (Ix n) K) a (.inr (.inl j)) = 0 := by
  apply low_zero hv
  rcases a with i | i | ⟨⟩
  · simp only [posOdd]; have := i.isLt; have := j.isLt; omega
  · exact absurd rfl (ha i)
  · simp only [posOdd]; have := j.isLt; omega

theorem low_rowE (m : Fin n) (b : Ix n) (hb : ∀ i, b ≠ .inl i) :
    (v : Matrix (Ix n) (Ix n) K) (.inl m) b = 0 := by
  apply low_zero hv
  rcases b with i | i | ⟨⟩
  · exact absurd rfl (hb i)
  · simp only [posOdd]; have := i.isLt; have := m.isLt; omega
  · simp only [posOdd]; have := m.isLt; omega

theorem low_pair (i j : Fin n) :
    ∑ k, (v : Matrix (Ix n) (Ix n) K) (.inl k) (.inl i) * (v : Matrix (Ix n) (Ix n) K) (.inr (.inl k)) (.inr (.inl j))
      = if i = j then 1 else 0 := by
  have h := Bf_act_of_mem hv.2 (Pi.single (.inl i) 1 : Ix n → K) (Pi.single (.inr (.inl j)) 1)
  have hx : ∀ a, act v (Pi.single (.inl i) 1 : Ix n → K) a = (v : Matrix (Ix n) (Ix n) K) a (.inl i) :=
    fun a => (entry_eq_act n v a _).symm
  have hw : ∀ a, act v (Pi.single (.inr (.inl j)) 1 : Ix n → K) a =
      (v : Matrix (Ix n) (Ix n) K) a (.inr (.inl j)) := fun a => (entry_eq_act n v a _).symm
  have h1 : ∀ k : Fin n, (v : Matrix (Ix n) (Ix n) K) (.inl k) (.inr (.inl j)) = 0 :=
    fun k => low_zero hv _ _ (by simp only [posOdd]; have := k.isLt; have := j.isLt; omega)
  have h2 : (v : Matrix (Ix n) (Ix n) K) (.inr (.inr ())) (.inr (.inl j)) = 0 := low_colF hv _ j (by simp)
  have hL : Bf (act v (Pi.single (.inl i) 1 : Ix n → K)) (act v (Pi.single (.inr (.inl j)) 1 : Ix n → K)) =
      ∑ k, (v : Matrix (Ix n) (Ix n) K) (.inl k) (.inl i) *
        (v : Matrix (Ix n) (Ix n) K) (.inr (.inl k)) (.inr (.inl j)) := by
    unfold Bf
    simp only [hx, hw, h1, h2, mul_zero, add_zero, zero_mul]
  have hR : Bf (Pi.single (.inl i) 1 : Ix n → K) (Pi.single (.inr (.inl j)) 1) = if i = j then 1 else 0 := by
    simp [Bf, Pi.single_apply, eq_comm]
  rw [← hL, h, hR]

theorem lblk_det : (ublk v : Matrix (Fin n) (Fin n) K).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · exact Finset.prod_eq_one fun i _ => low_diag hv _
  · intro i j hij
    apply low_zero hv
    simp only [posOdd]
    have : (i : ℕ) < j := hij
    exact_mod_cast this

end Low

section Low2

variable [Finite K] {v : GL (Ix n) K}

/-- the `E × E` block of `v ∈ U⁻` as an element of `GL`. -/
@[expose] noncomputable def lgl (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' (ublk v) (by rw [lblk_det hv]; exact isUnit_one)

theorem lgl_val (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) :
    ((lgl hv : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = ublk v := rfl

@[expose] def LTn (n : ℕ) (K : Type) [Field K] [Finite K] : Subgroup (GL (Fin n) K) :=
  utGrp (fun i : Fin n => -(i : ℤ)) (fun a b h => Fin.ext (by have := neg_injective h; simpa using this))

theorem lgl_mem_LTn (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) : lgl hv ∈ LTn n K := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · exact low_diag hv _
  · apply low_zero hv
    simp only [posOdd]
    have : (a : ℤ) < b := by simpa using hab
    exact_mod_cast this

theorem low_W (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) (m j : Fin n) :
    (v : Matrix (Ix n) (Ix n) K) (.inr (.inl m)) (.inr (.inl j)) =
      (((lgl hv)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j m := by
  set L := lgl hv with hL
  set W : Matrix (Fin n) (Fin n) K := fun m j => (v : Matrix (Ix n) (Ix n) K) (.inr (.inl m)) (.inr (.inl j)) with hW
  have h1 : (L : Matrix (Fin n) (Fin n) K)ᵀ * W = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := low_pair hv i j
    simp only [Matrix.transpose_apply, hL, lgl_val, ublk, hW]
    rw [this]
  have h2 : (((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ * (L : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    simp
  have : W = (((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ := by
    calc W = 1 * W := (one_mul _).symm
      _ = ((((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ * (L : Matrix (Fin n) (Fin n) K)ᵀ) * W := by rw [h2]
      _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have := congrFun (congrFun this m) j
  simpa [hW] using this

theorem act_v_F (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) (j : Fin n) :
    act v (Pi.single (.inr (.inl j)) 1 : Ix n → K) = act (lev (lgl hv)) (Pi.single (.inr (.inl j)) 1) := by
  funext a
  rw [← entry_eq_act, ← entry_eq_act]
  rcases a with i | i | ⟨⟩
  · have hz : (v : Matrix (Ix n) (Ix n) K) (.inl i) (.inr (.inl j)) = 0 :=
      low_zero hv _ _ (by simp only [posOdd]; have := i.isLt; have := j.isLt; omega)
    simp [lev_val, levMat, hz]
  · simp [lev_val, levMat, low_W hv]
  · simp [lev_val, levMat, low_colF hv]

theorem levi_decomp_low_aux (hv : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) :
    ∃ L ∈ LTn n K, ∃ q ∈ Qs n K true, v = lev L * q := by
  refine ⟨lgl hv, lgl_mem_LTn hv, (lev (lgl hv))⁻¹ * v, ?_, by simp⟩
  have hinv : (lev (lgl hv))⁻¹ = lev ((lgl hv)⁻¹) := (levHom.map_inv _).symm
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (lev_mem_iso _)) hv.2, ?_, ?_, ?_⟩
  · intro j
    have e : sd n true j = .inr (.inl j) := by simp [sd]
    rw [e, act_mul, act_v_F hv, act_inv_act]
  · intro w i
    have e : osd n true i = .inl i := by simp [osd, sd]
    rw [e, act_mul, hinv, act_lev_e]
    have hrow : ∀ j, act v w (.inl j) = ∑ m, ((lgl hv : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j m * w (.inl m) := by
      intro j
      simp only [act, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [low_rowE hv, lgl_val, ublk]
    simp only [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m : Fin n, ∑ j, (((lgl hv)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j *
        (((lgl hv : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j m * w (.inl m)) = (if i = m then 1 else 0) * w (.inl m) := by
      intro m
      have h := congrFun (congrFun (congrArg (fun x : GL (Fin n) K => (x : Matrix (Fin n) (Fin n) K))
        (inv_mul_cancel (lgl hv))) i) m
      simp only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at h
      have e2 : ∑ j, (((lgl hv)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j *
          (((lgl hv : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j m * w (.inl m)) =
          (∑ j, (((lgl hv)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j *
            ((lgl hv : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j m) * w (.inl m) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2, h]
    simp only [this]
    simp
  · rw [entry_eq_act n _ (.inr (.inr ())) (.inr (.inr ())), act_mul, hinv, act_lev_z, ← entry_eq_act]
    exact low_diag hv _

theorem levi_decomp_low (hu : v ∈ unipOdd (K := K) (fun a => - posOdd n a)
    (fun a b hab => posOdd_injective n (neg_injective hab))) :
    ∃ L ∈ LTn n K, ∃ q ∈ Qs n K true, v = q * lev L := by
  obtain ⟨L, hL, q, hq, e⟩ := levi_decomp_low_aux (Subgroup.inv_mem _ hu)
  refine ⟨L⁻¹, Subgroup.inv_mem _ hL, q⁻¹, Subgroup.inv_mem _ hq, ?_⟩
  have hl : lev L⁻¹ = (lev L)⁻¹ := levHom.map_inv L
  rw [hl]
  calc v = (v⁻¹)⁻¹ := (inv_inv v).symm
    _ = (lev L * q)⁻¹ := by rw [e]
    _ = q⁻¹ * (lev L)⁻¹ := by group

end Low2

end CFSG.LeanEval.Ore
