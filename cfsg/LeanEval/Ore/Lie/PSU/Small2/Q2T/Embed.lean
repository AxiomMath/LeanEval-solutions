module

public import LeanEval.Ore.Lie.PSU.RankGauss.Eigen
public import LeanEval.Ore.Lie.PSU.RankGauss.IxGroup

/-!
# Piece C3: embedding `GL_4` on the coordinates `{0, 1, n-2, n-1}` of `GL_n`

`A ↦ 1 + P (A - 1) Pᵀ` where `P` is the `n × 4` matrix of the coordinate inclusion; it maps `SU_4`
into `SU_n` for `4 ≤ n`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Q2T

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {n : ℕ}

/-- the coordinate inclusion `Fin 4 → Fin n` -/
@[expose] def eIdx (hn : 4 ≤ n) (a : Fin 4) : Fin n :=
  ⟨if a.val < 2 then a.val else n - 4 + a.val, by have := a.isLt; split_ifs <;> omega⟩

theorem eIdx_inj (hn : 4 ≤ n) {a b : Fin 4} : eIdx hn a = eIdx hn b ↔ a = b := by
  have := a.isLt; have := b.isLt
  simp only [eIdx, Fin.ext_iff]
  split_ifs <;> omega

theorem rev_eIdx (hn : 4 ≤ n) (a : Fin 4) : Fin.rev (eIdx hn a) = eIdx hn (Fin.rev a) := by
  have := a.isLt
  simp only [eIdx, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

/-- the `n × 4` coordinate matrix -/
@[expose] def Pm (K : Type) [Field K] (hn : 4 ≤ n) : Matrix (Fin n) (Fin 4) K :=
  Matrix.of fun i a => if i = eIdx hn a then 1 else 0

variable (hn : 4 ≤ n)

theorem PtP : (Pm K hn)ᵀ * Pm K hn = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pm, Matrix.of_apply]
  rw [Finset.sum_eq_single (eIdx hn a)]
  · simp [eIdx_inj, Matrix.one_apply]
  · intro i _ hi; simp [hi]
  · simp

theorem Jn_apply_rev {m : ℕ} (i j : Fin m) :
    (Jn m : Matrix (Fin m) (Fin m) K) i j = if i = Fin.rev j then 1 else 0 := by
  simp only [Jn, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  have := i.isLt; have := j.isLt
  congr 1
  apply propext
  omega

theorem JP : (Jn n : Matrix (Fin n) (Fin n) K) * Pm K hn = Pm K hn * (Jn 4 : Matrix (Fin 4) (Fin 4) K) := by
  classical
  ext i a
  simp only [Matrix.mul_apply, Pm, Matrix.of_apply, Jn_apply_rev]
  rw [Finset.sum_eq_single (eIdx hn a), Finset.sum_eq_single (Fin.rev a)]
  · simp [rev_eIdx]
  · intro b _ hb; simp [hb]
  · simp
  · intro k _ hk; simp [hk]
  · simp

theorem PJ : (Pm K hn)ᵀ * (Jn n : Matrix (Fin n) (Fin n) K) = (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (Pm K hn)ᵀ := by
  have h := congrArg Matrix.transpose (JP (K := K) hn)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Jn_transpose, Jn_transpose] at h
  exact h

/-- `X ↦ P X Pᵀ` -/
@[expose] def cp (X : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin n) (Fin n) K :=
  Pm K hn * X * (Pm K hn)ᵀ

theorem cp_add (X Y : Matrix (Fin 4) (Fin 4) K) : cp hn (X + Y) = cp hn X + cp hn Y := by
  simp [cp, Matrix.mul_add, Matrix.add_mul]

theorem cp_sub (X Y : Matrix (Fin 4) (Fin 4) K) : cp hn (X - Y) = cp hn X - cp hn Y := by
  simp [cp, Matrix.mul_sub, Matrix.sub_mul]

theorem cp_zero : cp hn (0 : Matrix (Fin 4) (Fin 4) K) = 0 := by simp [cp]

theorem cp_mul (X Y : Matrix (Fin 4) (Fin 4) K) : cp hn X * cp hn Y = cp hn (X * Y) := by
  have := PtP (K := K) hn
  simp only [cp, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Pm K hn)ᵀ, this, Matrix.one_mul]

theorem J_cp (X : Matrix (Fin 4) (Fin 4) K) : (Jn n : Matrix (Fin n) (Fin n) K) * cp hn X = cp hn ((Jn 4 : Matrix (Fin 4) (Fin 4) K) * X) := by
  simp only [cp, ← Matrix.mul_assoc, JP hn]

theorem cp_J (X : Matrix (Fin 4) (Fin 4) K) : cp hn X * (Jn n : Matrix (Fin n) (Fin n) K) = cp hn (X * (Jn 4 : Matrix (Fin 4) (Fin 4) K)) := by
  simp only [cp, Matrix.mul_assoc, PJ hn]

theorem adjN_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) : adjN σ (A + B) = adjN σ A + adjN σ B := by
  ext i j; simp [adjN]

theorem adjN_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) : adjN σ (A - B) = adjN σ A - adjN σ B := by
  ext i j; simp [adjN]

theorem Pm_map : (Pm K hn).map σ = Pm K hn := by
  classical
  ext i a
  simp only [Pm, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem adjN_cp (X : Matrix (Fin 4) (Fin 4) K) : adjN σ (cp hn X) = cp hn (adjN σ X) := by
  have hPt : ((Pm K hn)ᵀ).map σ = (Pm K hn)ᵀ := by
    ext a i; simp only [Matrix.map_apply, Matrix.transpose_apply]
    have := congrFun (congrFun (Pm_map (σ := σ) hn) i) a
    simpa using this
  simp only [adjN, cp, Matrix.map_mul, Pm_map, hPt, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- the embedding on matrices -/
@[expose] def emb (A : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin n) (Fin n) K := 1 + cp hn (A - 1)

theorem emb_one : emb hn (1 : Matrix (Fin 4) (Fin 4) K) = 1 := by simp [emb, cp_zero]

theorem emb_mul (A B : Matrix (Fin 4) (Fin 4) K) : emb hn A * emb hn B = emb hn (A * B) := by
  have h : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
  simp only [emb, h, cp_add, ← cp_mul]
  noncomm_ring

theorem adjN_emb (A : Matrix (Fin 4) (Fin 4) K) : adjN σ (emb hn A) = emb hn (adjN σ A) := by
  simp [emb, adjN_add, adjN_sub, adjN_cp, adjN_one]

theorem emb_unitary {A : Matrix (Fin 4) (Fin 4) K}
    (hA : adjN σ A * (Jn 4 : Matrix (Fin 4) (Fin 4) K) * A = Jn 4) :
    adjN σ (emb hn A) * (Jn n : Matrix (Fin n) (Fin n) K) * emb hn A = Jn n := by
  rw [adjN_emb]
  have h0 : (adjN σ A - 1) * (Jn 4 : Matrix (Fin 4) (Fin 4) K) +
      (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (A - 1) +
      (adjN σ A - 1) * (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (A - 1) = 0 := by
    have : (adjN σ A - 1) * (Jn 4 : Matrix (Fin 4) (Fin 4) K) +
      (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (A - 1) +
      (adjN σ A - 1) * (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (A - 1) =
      adjN σ A * Jn 4 * A - Jn 4 := by noncomm_ring
    rw [this, hA, sub_self]
  have e : emb hn (adjN σ A) * (Jn n : Matrix (Fin n) (Fin n) K) * emb hn A =
      Jn n + cp hn ((adjN σ A - 1) * (Jn 4 : Matrix (Fin 4) (Fin 4) K) +
        (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (A - 1) +
        (adjN σ A - 1) * (Jn 4 : Matrix (Fin 4) (Fin 4) K) * (A - 1)) := by
    simp only [emb, cp_add, add_mul, mul_add, one_mul, mul_one, cp_J, J_cp, ← cp_mul]
    abel
  rw [e, h0, cp_zero, add_zero]

theorem det_emb (A : Matrix (Fin 4) (Fin 4) K) : (emb hn A).det = A.det := by
  have h := PtP (K := K) hn
  have : (emb hn A) = 1 + Pm K hn * ((A - 1) * (Pm K hn)ᵀ) := by
    simp only [emb, cp, Matrix.mul_assoc]
  rw [this, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]
  simp

/-- the embedding as a monoid hom on matrices -/
@[expose] def embHom : Matrix (Fin 4) (Fin 4) K →* Matrix (Fin n) (Fin n) K where
  toFun := emb hn
  map_one' := emb_one hn
  map_mul' A B := (emb_mul hn A B).symm

/-- the embedding `GL₄ → GLₙ` -/
@[expose] def embG : GL (Fin 4) K →* GL (Fin n) K := Units.map (embHom hn)

theorem coe_embG (A : GL (Fin 4) K) :
    ((embG hn A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = emb hn (A : Matrix (Fin 4) (Fin 4) K) := rfl

theorem embG_mem {A : GL (Fin 4) K} (hA : A ∈ SUn σ 4) : embG hn A ∈ SUn σ n := by
  refine ⟨?_, by rw [coe_embG, det_emb]; exact hA.2⟩
  show adjN σ ((embG hn A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Jn n *
    ((embG hn A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Jn n
  rw [coe_embG]
  exact emb_unitary hn hA.1

end CFSG.LeanEval.Ore.SUn.Q2T
