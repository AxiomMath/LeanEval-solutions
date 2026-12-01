module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZStep
public import LeanEval.Ore.Lie.PSL.SmallField.F3.T3Data3
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitLarge
public import Mathlib.Data.ZMod.Basic

/-!
Base case `n = 3` over `F₃` for `RFactZ`.  Kernel-checked tables (`T3Data3`): `z3_cover1` conjugates
`A` into one of 10 representatives, `z3_cover2`/`z3_valid` handle all `(c0, r0)` for each
representative; over `ZMod 3`, transported by `ZMod.ringEquivOfPrime`.  Numerics: `z3.py` (only
transvections and the class `diag(1,-1,-1)` fail, both excluded by `GoodZ`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix

/-- code of a `3 × 3` matrix over `ZMod 3` -/
@[expose] def mcode (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) : ℕ :=
  (M 0 0).val + 3 * (M 0 1).val + 9 * (M 0 2).val + 27 * (M 1 0).val + 81 * (M 1 1).val +
    243 * (M 1 2).val + 729 * (M 2 0).val + 2187 * (M 2 1).val + 6561 * (M 2 2).val

theorem dm3_aux : ∀ a b c d e f g h k : ZMod 3,
    dm3 (a.val + 3 * b.val + 9 * c.val + 27 * d.val + 81 * e.val + 243 * f.val + 729 * g.val +
      2187 * h.val + 6561 * k.val) = !![a, b, c; d, e, f; g, h, k] := by
  decide +kernel

theorem dm3_mcode (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) : dm3 (mcode M) = M := by
  rw [mcode, dm3_aux]; exact (Matrix.eta_fin_three M).symm

theorem mcode_lt (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) : mcode M < 19683 := by
  have h : ∀ x : ZMod 3, x.val < 3 := fun x => ZMod.val_lt x
  have := h (M 0 0); have := h (M 0 1); have := h (M 0 2); have := h (M 1 0); have := h (M 1 1)
  have := h (M 1 2); have := h (M 2 0); have := h (M 2 1); have := h (M 2 2)
  unfold mcode; omega

theorem mul3_eq' (A B : Matrix (Fin 3) (Fin 3) (ZMod 3)) : mul3 A B = A * B := (mul3_eq A B).symm

theorem det3_eq (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : det3 A = A.det := by
  rw [Matrix.det_fin_three, det3]; ring

section transport

variable {K : Type*} [Field K] [Fintype K]

theorem rankOne3_rank_one (e : ZMod 3 ≃+* K) (M : Matrix (Fin 3) (Fin 3) K)
    (h : RankOne3 (M.map e.symm)) : M.rank = 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hM : M = vecMulVec (e ∘ a) (e ∘ b) := by
    ext i j
    have := congrFun (congrFun hab i) j
    simp only [Matrix.map_apply, vecMulVec_apply] at this ⊢
    have := congrArg e this
    simpa using this
  have hle : M.rank ≤ 1 := by
    rw [hM]; exact Matrix.rank_vecMulVec_le _ _
  have hne : M ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hh; push Not at hh; exact ha (funext hh)
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hh; push Not at hh; exact hb (funext hh)
    have := congrFun (congrFun hM i) j
    rw [h0] at this
    simp only [Matrix.zero_apply, vecMulVec_apply, Function.comp_apply] at this
    exact mul_ne_zero ((map_ne_zero e).2 hi) ((map_ne_zero e).2 hj) this.symm
  have hpos : M.rank ≠ 0 := fun h0 => hne (eq_zero_of_rank_zero M h0)
  omega

theorem map_mulVec_eq (e : ZMod 3 ≃+* K) {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 3))
    (v : Fin n → ZMod 3) : (M.map e) *ᵥ (e ∘ v) = e ∘ (M *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec e.toRingHom M v i).symm

theorem map_vecMul_eq (e : ZMod 3 ≃+* K) {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 3))
    (v : Fin n → ZMod 3) : (e ∘ v) ᵥ* (M.map e) = e ∘ (v ᵥ* M) :=
  funext fun i => (RingHom.map_vecMul e.toRingHom M v i).symm

theorem map_dot_eq (e : ZMod 3 ≃+* K) {n : ℕ} (v w : Fin n → ZMod 3) :
    e (v ⬝ᵥ w) = (e ∘ v) ⬝ᵥ (e ∘ w) := RingHom.map_dotProduct e.toRingHom v w

theorem matrix_map_sub_one {L : Type*} [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M - 1).map f = M.map f - 1 := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]

theorem matrix_map_add_one {L : Type*} [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M + 1).map f = M.map f + 1 := by
  rw [Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f)]

end transport


theorem T3Z {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 3)
    (A : Matrix (Fin 3) (Fin 3) K) (hA : GoodZ A) (c0 r0 : Fin 3 → K) (hc : c0 ≠ 0)
    (hr : r0 ≠ 0) : RFactZ A c0 r0 := by
  obtain ⟨hdet, hr1, hr2, -, -⟩ := hA
  let e : ZMod 3 ≃+* K := ZMod.ringEquivOfPrime K Nat.prime_three hK
  set A0 : Matrix (Fin 3) (Fin 3) (ZMod 3) := A.map e.symm with hA0
  have hdet0 : det3 A0 = 1 := by
    rw [det3_eq]
    have h := (RingHom.map_det e.symm.toRingHom A).symm
    change A0.det = e.symm A.det at h
    rw [h, hdet, map_one]
  have h1 := z3_cover1 (mcode A0) (mcode_lt A0)
  rw [Z3Cover1, dm3_mcode] at h1
  rcases h1 hdet0 with ⟨hne, hT1, hT2, hTA⟩ | hrk | hrk
  swap
  · exfalso
    apply hr1
    apply rankOne3_rank_one e
    have : (A - 1).map e.symm = A0 - 1 := matrix_map_sub_one e.symm.toRingHom A
    rw [this]; exact hrk
  swap
  · exfalso
    apply hr2
    apply rankOne3_rank_one e
    have : (A + 1).map e.symm = A0 + 1 := matrix_map_add_one e.symm.toRingHom A
    rw [this]; exact hrk
  set ent := z3Entry (mcode A0) with hent
  set T := dm3 (ent / 16) with hT
  set Ti := adj3 T with hTi
  simp only [mul3_eq'] at hT1 hT2 hTA
  have hrepA : T * A0 * Ti = dm3 (z3Reps.getD (ent % 16) 0) := hTA
  -- the class index is below 10
  have hi10 : ent % 16 < 10 := by
    by_contra hge
    have hnil : z3Reps.getD (ent % 16) 0 = 0 := by
      apply List.getD_eq_default
      have : z3Reps.length = 10 := by decide
      omega
    rw [hnil] at hrepA
    have h0 : dm3 0 = 0 := by decide
    rw [h0] at hrepA
    have : A0 = 0 := by
      have e1 : Ti * (T * A0 * Ti) * T = A0 := by
        calc Ti * (T * A0 * Ti) * T = (Ti * T) * A0 * (Ti * T) := by simp only [mul_assoc]
          _ = A0 := by rw [hT2]; simp
      rw [← e1, hrepA]; simp
    rw [this] at hdet0
    have : det3 (0 : Matrix (Fin 3) (Fin 3) (ZMod 3)) = 0 := by decide
    rw [this] at hdet0
    exact zero_ne_one hdet0
  set i : Fin 10 := ⟨ent % 16, hi10⟩ with hi
  have hc' : T *ᵥ (e.symm ∘ c0) ≠ 0 := by
    intro h
    apply hc
    have h2 : Ti *ᵥ (T *ᵥ (e.symm ∘ c0)) = e.symm ∘ c0 := by
      rw [Matrix.mulVec_mulVec, hT2, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_zero] at h2
    funext j
    have := congrFun h2 j
    simpa using this.symm
  have hr' : (e.symm ∘ r0) ᵥ* Ti ≠ 0 := by
    intro h
    apply hr
    have h2 : ((e.symm ∘ r0) ᵥ* Ti) ᵥ* T = e.symm ∘ r0 := by
      rw [Matrix.vecMul_vecMul, hT2, Matrix.vecMul_one]
    rw [h, Matrix.zero_vecMul] at h2
    funext j
    have := congrFun h2 j
    simpa using this.symm
  obtain ⟨t, ht, hφ, hf⟩ := z3_cover2 i (T *ᵥ (e.symm ∘ c0)) ((e.symm ∘ r0) ᵥ* Ti) hc' hr'
  have hv := z3_valid i t ht
  have hrep : dm3 (z3Reps.getD i 0) = T * A0 * Ti := hrepA.symm
  have hv' : ValidF (T * A0 * Ti) t := by rw [← hrep]; exact hv
  have key := valid_to_rfact e (T * A0 * Ti) t hv' (e ∘ (T *ᵥ (e.symm ∘ c0)))
    (e ∘ ((e.symm ∘ r0) ᵥ* Ti)) ?_ ?_
  · -- conjugate back
    have hT1K : (Ti.map e) * (T.map e) = 1 := by
      rw [← Matrix.map_mul, hT2]; exact Matrix.map_one _ (map_zero e) (map_one e)
    have hT2K : (T.map e) * (Ti.map e) = 1 := by
      rw [← Matrix.map_mul, hT1]; exact Matrix.map_one _ (map_zero e) (map_one e)
    have h := rfactZ_conj (by norm_num : 2 ≤ 3) (Ti.map e) (T.map e) hT1K hT2K key
    have eA : (Ti.map e) * ((T * A0 * Ti).map e) * (T.map e) = A := by
      rw [Matrix.map_mul, Matrix.map_mul]
      calc (Ti.map e) * ((T.map e) * (A0.map e) * (Ti.map e)) * (T.map e)
          = ((Ti.map e) * (T.map e)) * (A0.map e) * ((Ti.map e) * (T.map e)) := by
            simp only [mul_assoc]
        _ = A := by
            rw [hT1K, one_mul, mul_one, hA0]; ext i j; simp
    have ec : (Ti.map e) *ᵥ (e ∘ (T *ᵥ (e.symm ∘ c0))) = c0 := by
      rw [map_mulVec_eq, Matrix.mulVec_mulVec, hT2, Matrix.one_mulVec]; funext j; simp
    have er : (e ∘ ((e.symm ∘ r0) ᵥ* Ti)) ᵥ* (T.map e) = r0 := by
      rw [map_vecMul_eq, Matrix.vecMul_vecMul, hT2, Matrix.vecMul_one]; funext j; simp
    rwa [eA, ec, er] at h
  · -- φ condition
    intro h0
    apply hφ
    have h1 : e (dv3 t.2.2.2.2.2.2 ⬝ᵥ (T *ᵥ (e.symm ∘ c0))) = 0 := by
      rw [map_dot_eq]; exact h0
    exact e.injective (by simpa using h1)
  · intro h0
    apply hf
    have h1 : e (((e.symm ∘ r0) ᵥ* Ti) ⬝ᵥ dv3 t.2.2.2.2.2.1) = 0 := by
      rw [map_dot_eq]; exact h0
    exact e.injective (by simpa using h1)

end CFSG.LeanEval.Ore.F3
