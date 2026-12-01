module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Levi
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Blk
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.Cell
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# `big_cell` split into a geometric frame condition and its linear-algebra consequence

Frame `(E,F) = (k⟨eᵢ⟩, k⟨fᵢ⟩)` for `k ∈ Iso`.  `FrameCond g k` says
 (1) `gE` is opposite to `F` (`gE ∩ F^⊥ = 0`, i.e. the Gram matrix `B(g k eᵢ, k fⱼ)` is invertible), and
 (2) `(g - 1)(E ⊕ F)^⊥ ⊆ gE ⊕ F` (the pivot on the anisotropic plane is `1`), `(E⊕F)^⊥ = k A`.
Verified numerically (3000/3000 random `(g,k)` in `SO⁻_6(3)`): `FrameCond g k ⟺ k⁻¹ g k ∈ Q⁻·Lev(GL_m)·Q⁺`.

NOTE: an induction through the isotropic-line parabolic does NOT work: its radicals `Z^±` are strictly
larger than `Q^±` (index `q^{m-1}`), so line-LDU factors do not land in `Q^±`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- the `j`-th column of `k`. -/
@[expose] def col (k : GL (Idx m) K) (j : Idx m) : Idx m → K :=
  (k : Matrix (Idx m) (Idx m) K).mulVec (Pi.single j 1)

/-- Frame condition for `g` w.r.t. the frame `k·(standard frame)`. -/
@[expose] def FrameCond (b c : K) (g k : GL (Idx m) K) : Prop :=
  (Matrix.of fun i j : Fin m => polar (Q m K b c)
      ((g : Matrix (Idx m) (Idx m) K).mulVec (col k (.inl i))) (col k (.inr (.inl j)))).det ≠ 0 ∧
  ∀ a : Fin 2, ((g : Matrix (Idx m) (Idx m) K) - 1).mulVec (col k (.inr (.inr a))) ∈
    Submodule.span K (Set.range (fun i : Fin m =>
        (g : Matrix (Idx m) (Idx m) K).mulVec (col k (.inl i))) ∪
      Set.range (fun j : Fin m => col k (.inr (.inl j))))

theorem polar_iso (b c : K) {k : GL (Idx m) K} (hk : k ∈ Iso m K b c) (v w : Idx m → K) :
    polar (Q m K b c) ((k : Matrix (Idx m) (Idx m) K) *ᵥ v) ((k : Matrix (Idx m) (Idx m) K) *ᵥ w) =
      polar (Q m K b c) v w := by
  have hq := (mem_Iso_iff b c k).1 hk
  unfold polar
  rw [← Matrix.mulVec_add, hq, hq, hq]

theorem polar_f (b c : K) (v : Idx m → K) (j : Fin m) :
    polar (Q m K b c) v (Pi.single (.inr (.inl j)) 1) = v (.inl j) := by
  unfold polar
  rw [Q_side b c false, Q_side b c false, Q_side b c false]
  simp only [eI, oI, aI, Pi.add_apply, Pi.single_apply]
  simp [Finset.sum_add_distrib, mul_add, add_mul]

/-- The Levi part delivered by the cell: determinant `1`, and `P = 1` or `P` non-scalar. -/
@[expose] def PGood (P : GL (Fin m) K) : Prop :=
  (P : Matrix (Fin m) (Fin m) K).det = 1 ∧ (P = 1 ∨ ∀ a : K, (P : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
    (Nat.card K = 2 → ((P : Matrix (Fin m) (Fin m) K) - 1).rank ≠ 1)

/-- The same condition on the `E`-block of `k⁻¹ g k` (this block is the Levi part `P` of the cell). -/
@[expose] def FramePGood (g k : GL (Idx m) K) : Prop :=
  (tEE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)).det = 1 ∧
    (tEE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 1 ∨
      ∀ a : K, tEE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ≠ a • 1)

/-- `FramePGood` plus, for `|K| = 2`, the `E`-block of `k⁻¹ g k` is not a transvection. -/
@[expose] def FramePGood2 (g k : GL (Idx m) K) : Prop :=
  FramePGood g k ∧ (Nat.card K = 2 →
    (tEE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank ≠ 1)

theorem frame_to_blocks (b c : K) (g k : GL (Idx m) K) (hk : k ∈ Iso m K b c)
    (h : FrameCond b c g k) :
    ∃ R : GL (Fin m) K, (R : Matrix (Fin m) (Fin m) K) =
        tEE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
      tAA ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) =
        1 + tAE ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *
          ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          tEA ((k⁻¹ * g * k : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) := by
  classical
  set H : GL (Idx m) K := k⁻¹ * g * k with hH
  set Hm : Matrix (Idx m) (Idx m) K := (H : Matrix (Idx m) (Idx m) K) with hHm
  have hHmat : Hm = ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) * (g : Matrix (Idx m) (Idx m) K) *
      (k : Matrix (Idx m) (Idx m) K) := by rw [hHm, hH]; simp [Units.val_mul]
  have hkk : ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) * (k : Matrix (Idx m) (Idx m) K) = 1 :=
    k.inv_mul
  have hkk' : (k : Matrix (Idx m) (Idx m) K) * ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) = 1 :=
    k.mul_inv
  have hgk : (g : Matrix (Idx m) (Idx m) K) * (k : Matrix (Idx m) (Idx m) K) =
      (k : Matrix (Idx m) (Idx m) K) * Hm := by
    rw [hHmat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hkk', Matrix.one_mul]
  -- (1) Gram matrix
  have hgram : (Matrix.of fun i j : Fin m => polar (Q m K b c)
      ((g : Matrix (Idx m) (Idx m) K) *ᵥ col k (.inl i)) (col k (.inr (.inl j)))) = (tEE Hm)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, col, Matrix.mulVec_mulVec, hgk]
    rw [← Matrix.mulVec_mulVec, polar_iso b c hk, polar_f, Matrix.mulVec_single_one]
    rfl
  have hdet : (tEE Hm).det ≠ 0 := by
    have := h.1
    rw [hgram, Matrix.det_transpose] at this
    exact this
  set R : GL (Fin m) K := Matrix.GeneralLinearGroup.mk'' (tEE Hm) (isUnit_iff_ne_zero.2 hdet) with hR
  have hRm : (R : Matrix (Fin m) (Fin m) K) = tEE Hm := rfl
  refine ⟨R, rfl, ?_⟩
  -- (2) the span condition, transported to `H`
  let φ : (Idx m → K) →ₗ[K] (Idx m → K) :=
    Matrix.toLin' ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K)
  have hφ : ∀ v, φ v = ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ v := fun v => rfl
  let w : Fin m ⊕ Fin m → (Idx m → K) :=
    Sum.elim (fun i => Hm *ᵥ Pi.single (.inl i) 1) (fun j => Pi.single (.inr (.inl j)) 1)
  have hmem : ∀ a : Fin 2, (Hm - 1) *ᵥ Pi.single (.inr (.inr a)) (1 : K) ∈
      Submodule.span K (Set.range w) := by
    intro a
    have h2 := h.2 a
    have hle : Submodule.span K (Set.range (fun i : Fin m =>
          (g : Matrix (Idx m) (Idx m) K) *ᵥ col k (.inl i)) ∪
        Set.range (fun j : Fin m => col k (.inr (.inl j)))) ≤
        (Submodule.span K (Set.range w)).comap φ := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> simp only [SetLike.mem_coe, Submodule.mem_comap]
      · have : φ ((g : Matrix (Idx m) (Idx m) K) *ᵥ col k (.inl i)) = Hm *ᵥ Pi.single (.inl i) 1 := by
          rw [hφ, col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHmat]
        rw [this]
        exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
      · have : φ (col k (.inr (.inl j))) = Pi.single (.inr (.inl j)) 1 := by
          rw [hφ, col, Matrix.mulVec_mulVec, hkk, Matrix.one_mulVec]
        rw [this]
        exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
    have h3 := hle h2
    have : φ (((g : Matrix (Idx m) (Idx m) K) - 1) *ᵥ col k (.inr (.inr a))) =
        (Hm - 1) *ᵥ Pi.single (.inr (.inr a)) (1 : K) := by
      rw [hφ, col, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [hHmat]
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hkk]
    rw [Submodule.mem_comap, this] at h3
    exact h3
  choose α hα using fun a => (Submodule.mem_span_range_iff_exists_fun K).1 (hmem a)
  have hE : ∀ a l, (tEE Hm *ᵥ (fun i => α a (.inl i))) l = tEA Hm l a := by
    intro a l
    have := congrFun (hα a) (.inl l)
    simp only [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
      Sum.elim_inl, Sum.elim_inr, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Matrix.mulVec_single_one] at this
    simp [Matrix.mulVec, dotProduct, tEE, tEA, Pi.single_apply, mul_comm] at this ⊢
    exact this
  have hA : ∀ a s, (tAE Hm *ᵥ (fun i => α a (.inl i))) s = tAA Hm s a - (1 : Matrix (Fin 2) (Fin 2) K) s a := by
    intro a s
    have := congrFun (hα a) (.inr (.inr s))
    simp only [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w,
      Sum.elim_inl, Sum.elim_inr, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Matrix.mulVec_single_one] at this
    simp [Matrix.mulVec, dotProduct, tAE, tAA, Pi.single_apply, mul_comm, Matrix.one_apply] at this ⊢
    exact this
  have hRinv : ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * tEE Hm = 1 := by
    rw [← hRm]; exact R.inv_mul
  ext s a
  have hα' : (fun i => α a (.inl i)) = ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
      (tEA Hm *ᵥ Pi.single a (1 : K)) := by
    have e : tEE Hm *ᵥ (fun i => α a (.inl i)) = tEA Hm *ᵥ Pi.single a (1 : K) := by
      funext l; rw [hE a l]; simp [Matrix.mulVec_single_one]
    rw [← e, Matrix.mulVec_mulVec, hRinv, Matrix.one_mulVec]
  have := hA a s
  rw [hα', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
  have this' : (tAE Hm * ((R⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * tEA Hm) s a =
      tAA Hm s a - (1 : Matrix (Fin 2) (Fin 2) K) s a := this
  rw [Matrix.add_apply]
  linear_combination (-1 : K) * this'

/-- (C-transport) A frame satisfying the condition puts `k⁻¹ g k` into the cell: block LDU. -/
theorem frame_to_cell [Finite K] (b c : K) (g k : GL (Idx m) K) (hg : g ∈ Iso m K b c)
    (hk : k ∈ Iso m K b c) (h : FrameCond b c g k ∧ FramePGood2 g k) :
    ∃ um ∈ Qs m K b c true, ∃ up ∈ Qs m K b c false, ∃ P : GL (Fin m) K, PGood P ∧
      k⁻¹ * g * k = um * lev P * up := by
  obtain ⟨R, hR, hpiv⟩ := frame_to_blocks b c g k hk h.1
  have hHI : k⁻¹ * g * k ∈ Iso m K b c :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hk) hg) hk
  obtain ⟨um, hum, up, hup, e⟩ := cell_of_cond b c (k⁻¹ * g * k) hHI R hR hpiv
  refine ⟨um, hum, up, hup, R, ⟨?_, ?_, ?_⟩, e⟩
  · rw [hR]; exact h.2.1.1
  · rcases h.2.1.2 with h1 | h1
    · left; apply Units.ext; rw [hR, h1]; rfl
    · right; intro a; rw [hR]; exact h1 a
  · intro h2; rw [hR]; exact h.2.2 h2

end CFSG.LeanEval.Ore.OmegaMinus
