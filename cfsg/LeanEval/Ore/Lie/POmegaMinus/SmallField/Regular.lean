module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.LevBlocks
public import LeanEval.Ore.Lie.POmegaMinus.SmallField.WeakRegAlg
public import LeanEval.Ore.Lie.POmegaMinus.Stable

/-!
# (B) Regularity of `Lev(A)` on `Q^±` for weakly regular `A`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem triR_conj {s : Bool} {l l' g : Matrix (Idx m) (Idx m) K}
    (hl : ∀ a b, rk m s a ≠ rk m s b → l a b = 0) (hl' : ∀ a b, rk m s a ≠ rk m s b → l' a b = 0)
    (hll : l * l' = 1) (hg : TriR m s g) : TriR m s (l * g * l') := by
  intro a b hab
  have hN : (l * (g - 1) * l') a b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : rk m s a = rk m s k
    · by_cases h2 : rk m s j = rk m s b
      · have : (g - 1) k j = 0 := by
          rw [Matrix.sub_apply, hg k j (by omega)]; simp [Matrix.one_apply]
        rw [this]; simp
      · rw [hl' j b h2]; simp
    · rw [hl a k h1]; simp
  have : l * g * l' = 1 + l * (g - 1) * l' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hll]; abel
  rw [this, Matrix.add_apply, hN]; simp [Matrix.one_apply]

theorem lev_inv' (A : GL (Fin m) K) : lev A⁻¹ = (lev A)⁻¹ := levHom.map_inv A

theorem lev_bd_inv (s : Bool) (A : GL (Fin m) K) (a b : Idx m) (h : rk m s a ≠ rk m s b) :
    (((lev A)⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) a b = 0 := by
  rw [← lev_inv']; exact lev_bd A⁻¹ s a b h

theorem triR_conj_gl (s : Bool) (A : GL (Fin m) K) {g : GL (Idx m) K}
    (hg : TriR m s (g : Matrix (Idx m) (Idx m) K)) :
    TriR m s ((lev A * g * (lev A)⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) := by
  have := triR_conj (s := s) (lev_bd A s) (lev_bd_inv s A)
    (Units.mul_inv _) hg
  simpa [Units.val_mul] using this

theorem Qs_conj (b c : K) (s : Bool) (A : GL (Fin m) K) {x : GL (Idx m) K}
    (hx : x ∈ Qs m K b c s) : lev A * x * (lev A)⁻¹ ∈ Qs m K b c s := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (lev_mem_iso b c A) hx.1)
    (Subgroup.inv_mem _ (lev_mem_iso b c A)), triR_conj_gl s A hx.2.1, ?_⟩
  have : (lev A * x * (lev A)⁻¹)⁻¹ = lev A * x⁻¹ * (lev A)⁻¹ := by group
  rw [this]
  exact triR_conj_gl s A hx.2.2

section Central

variable (s : Bool) (A : GL (Fin m) K) (X : Matrix (Idx m) (Idx m) K)

/-- block `E`/side × plane -/
@[expose] def Cm : Matrix (Fin m) (Fin 2) K := Matrix.of fun i j => X (eI m s i) (aI m j)
/-- block side × opposite -/
@[expose] def Bm : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => X (eI m s i) (oI m s j)
/-- block plane × opposite -/
@[expose] def Dm : Matrix (Fin 2) (Fin m) K := Matrix.of fun i j => X (aI m i) (oI m s j)

variable {s A X}

theorem comm_ea (h : X * (lev A : Matrix _ _ K) = (lev A : Matrix _ _ K) * X) :
    Ms s A * Cm s X = Cm s X := by
  ext i j
  have := congrFun (congrFun h (eI m s i)) (aI m j)
  simp only [Matrix.mul_apply, sum_idx s, lev_ee, lev_eo, lev_ea, lev_oe, lev_oo, lev_oa, lev_ae,
    lev_ao, lev_aa, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at this
  simp only [Matrix.mul_apply, Cm, Matrix.of_apply]
  simpa [Matrix.one_apply, Finset.sum_ite_eq] using this.symm

theorem comm_ao (h : X * (lev A : Matrix _ _ K) = (lev A : Matrix _ _ K) * X) :
    Dm s X * Mo s A = Dm s X := by
  ext i j
  have := congrFun (congrFun h (aI m i)) (oI m s j)
  simp only [Matrix.mul_apply, sum_idx s, lev_ee, lev_eo, lev_ea, lev_oe, lev_oo, lev_oa, lev_ae,
    lev_ao, lev_aa, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at this
  simp only [Matrix.mul_apply, Dm, Matrix.of_apply]
  simpa [Matrix.one_apply, Finset.sum_ite_eq] using this

theorem comm_eo (h : X * (lev A : Matrix _ _ K) = (lev A : Matrix _ _ K) * X) :
    Ms s A * Bm s X = Bm s X * Mo s A := by
  ext i j
  have := congrFun (congrFun h (eI m s i)) (oI m s j)
  simp only [Matrix.mul_apply, sum_idx s, lev_ee, lev_eo, lev_ea, lev_oe, lev_oo, lev_oa, lev_ae,
    lev_ao, lev_aa, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at this
  simp only [Matrix.mul_apply, Bm, Matrix.of_apply]
  exact this.symm

end Central

theorem alt_of_quad (B : Matrix (Fin m) (Fin m) K) (h : ∀ t : Fin m → K, t ⬝ᵥ (B *ᵥ t) = 0) :
    (∀ i, B i i = 0) ∧ ∀ i j, B i j = - B j i := by
  have hd : ∀ i, B i i = 0 := fun i => by
    have := h (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  refine ⟨hd, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hd i]; simp
  · have := h (Pi.single i 1 + Pi.single j 1)
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add, add_mul,
      Finset.sum_add_distrib] at this
    simp [hij, Ne.symm hij, hd] at this
    linear_combination this

theorem det_invT {A : GL (Fin m) K} (h : (A - 1 : Matrix (Fin m) (Fin m) K).det ≠ 0) :
    (invT A - 1 : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
  have e1 : invT A - 1 = (((A⁻¹ : GL (Fin m) K) : Matrix _ _ K) - 1)ᵀ := by
    unfold invT; rw [Matrix.transpose_sub, Matrix.transpose_one]
  have e2 : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1 =
      ((A⁻¹ : GL (Fin m) K) : Matrix _ _ K) * (-(A - 1 : Matrix (Fin m) (Fin m) K)) := by
    rw [neg_sub, Matrix.mul_sub, Matrix.mul_one]
    have : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (A : Matrix (Fin m) (Fin m) K) = 1 :=
      A.inv_mul
    rw [this]
  rw [e1, Matrix.det_transpose, e2, Matrix.det_mul, Matrix.det_neg]
  refine mul_ne_zero ?_ (mul_ne_zero (pow_ne_zero _ (by simp)) h)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (A⁻¹).isUnit).ne_zero

theorem mem_Iso_iff (b c : K) (g : GL (Idx m) K) :
    g ∈ Iso m K b c ↔ ∀ v, Q m K b c ((g : Matrix (Idx m) (Idx m) K).mulVec v) = Q m K b c v := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v; simp
    | mul x y _ _ hx hy =>
      intro v
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hx, hy]
    | inv x _ hx =>
      intro v
      have := hx (((x⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K).mulVec v)
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
      exact this.symm
  · intro h
    exact Subgroup.subset_closure h

theorem Q_side (b c : K) (s : Bool) (w : Idx m → K) :
    Q m K b c w = ∑ i, w (eI m s i) * w (oI m s i) + (w (aI m 0) ^ 2 + b * w (aI m 0) * w (aI m 1) +
      c * w (aI m 1) ^ 2) := by
  cases s <;> simp [Q, CFSG.MatrixModel.minusQuadCore, eI, oI, aI, mul_comm, add_assoc]

theorem eI_ne_oI (s : Bool) (i j : Fin m) : eI m s i ≠ oI m s j := by cases s <;> simp [eI, oI]
theorem aI_ne_oI (s : Bool) (i : Fin 2) (j : Fin m) : aI m i ≠ oI m s j := by cases s <;> simp [aI, oI]
theorem aI_ne_eI (s : Bool) (i : Fin 2) (j : Fin m) : aI m i ≠ eI m s j := by cases s <;> simp [aI, eI]
theorem oI_inj (s : Bool) {i j : Fin m} : oI m s i = oI m s j ↔ i = j := by cases s <;> simp [oI]
theorem eI_inj (s : Bool) {i j : Fin m} : eI m s i = eI m s j ↔ i = j := by cases s <;> simp [eI]
theorem aI_inj {i j : Fin 2} : aI m i = aI m j ↔ i = j := by simp [aI]

/-- Isometry + unitriangular shape + `D = 0` forces `B` to be alternating-type (`tᵀ B t = 0`). -/
theorem Bm_quad (b c : K) (s : Bool) {x : GL (Idx m) K} (hx : x ∈ Qs m K b c s)
    (hD : Dm s (x : Matrix (Idx m) (Idx m) K) = 0) (t : Fin m → K) :
    t ⬝ᵥ (Bm s (x : Matrix (Idx m) (Idx m) K) *ᵥ t) = 0 := by
  classical
  set X : Matrix (Idx m) (Idx m) K := (x : Matrix (Idx m) (Idx m) K) with hX
  let v : Idx m → K := fun a => ∑ j, t j * (if a = oI m s j then 1 else 0)
  have vo : ∀ i, v (oI m s i) = t i := fun i => by simp [v, oI_inj]
  have ve : ∀ i, v (eI m s i) = 0 := fun i => by simp [v, eI_ne_oI]
  have va : ∀ i, v (aI m i) = 0 := fun i => by simp [v, aI_ne_oI]
  have hXv : ∀ a, X.mulVec v a = ∑ j, X a (oI m s j) * t j := by
    intro a
    rw [Matrix.mulVec, dotProduct, sum_idx s]
    simp [ve, va, vo]
  have h1 : ∀ i, X.mulVec v (eI m s i) = (Bm s X *ᵥ t) i := by
    intro i; rw [hXv]; simp [Bm, Matrix.mulVec, dotProduct]
  have h2 : ∀ i, X.mulVec v (oI m s i) = t i := by
    intro i; rw [hXv]
    have : ∀ j, X (oI m s i) (oI m s j) = if oI m s i = oI m s j then 1 else 0 := fun j =>
      hx.2.1 _ _ (by rw [rk_oI, rk_oI])
    simp [this, oI_inj]
  have h3 : ∀ i, X.mulVec v (aI m i) = 0 := by
    intro i; rw [hXv]
    have : ∀ j, X (aI m i) (oI m s j) = 0 := fun j => by
      have := congrFun (congrFun hD i) j
      simpa [Dm] using this
    simp [this]
  have hq := (mem_Iso_iff b c x).1 hx.1 v
  rw [Q_side b c s, Q_side b c s, ← hX] at hq
  simp only [h1, h2, h3, vo, ve, va] at hq
  simpa [dotProduct, mul_comm] using hq

theorem det_Ms_Mo {A : GL (Fin m) K} (hA : (A - 1 : Matrix (Fin m) (Fin m) K).det ≠ 0) (s : Bool) :
    (Ms s A - 1 : Matrix (Fin m) (Fin m) K).det ≠ 0 ∧ (Mo s A - 1 : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
  cases s <;> simp only [Ms, Mo, if_true, Bool.false_eq_true, if_false]
  · exact ⟨hA, det_invT hA⟩
  · exact ⟨det_invT hA, hA⟩

theorem mul_left_cancel_det {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    (M : Matrix n n K) (C : Matrix n k K) (hM : (M - 1).det ≠ 0) (h : M * C = C) : C = 0 := by
  have h1 : (M - 1) * C = 0 := by rw [Matrix.sub_mul, h, Matrix.one_mul, sub_self]
  have hu : IsUnit (M - 1).det := isUnit_iff_ne_zero.2 hM
  calc C = ((M - 1)⁻¹ * (M - 1)) * C := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]

theorem mul_right_cancel_det {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    (M : Matrix n n K) (C : Matrix k n K) (hM : (M - 1).det ≠ 0) (h : C * M = C) : C = 0 := by
  have h1 : C * (M - 1) = 0 := by rw [Matrix.mul_sub, h, Matrix.mul_one, sub_self]
  have hu : IsUnit (M - 1).det := isUnit_iff_ne_zero.2 hM
  calc C = C * ((M - 1) * (M - 1)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]

theorem invT_mul_transpose (A : GL (Fin m) K) :
    invT A * (A : Matrix (Fin m) (Fin m) K)ᵀ = 1 := by
  unfold invT
  rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]

theorem transpose_mul_invT (A : GL (Fin m) K) :
    (A : Matrix (Fin m) (Fin m) K)ᵀ * invT A = 1 := by
  unfold invT
  rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one]

/-- (T) The centraliser of `Lev(A)` in `Q^±` is trivial for weakly regular `A`. -/
theorem central_trivial (b c : K) (s : Bool) {A : GL (Fin m) K}
    (hA : WeakReg (A : Matrix (Fin m) (Fin m) K)) {x : GL (Idx m) K} (hx : x ∈ Qs m K b c s)
    (hcomm : x * lev A = lev A * x) : x = 1 := by
  set X : Matrix (Idx m) (Idx m) K := (x : Matrix (Idx m) (Idx m) K) with hX
  have hc : X * (lev A : Matrix _ _ K) = (lev A : Matrix _ _ K) * X := by
    have := congrArg (fun g : GL (Idx m) K => (g : Matrix (Idx m) (Idx m) K)) hcomm
    simpa [Units.val_mul] using this
  obtain ⟨hMs, hMo⟩ := det_Ms_Mo hA.1 s
  have hC : Cm s X = 0 := mul_left_cancel_det _ _ hMs (comm_ea hc)
  have hD : Dm s X = 0 := mul_right_cancel_det _ _ hMo (comm_ao hc)
  obtain ⟨hd, hsk⟩ := alt_of_quad _ (Bm_quad b c s hx hD)
  have hB : Bm s X = 0 := by
    have heo := comm_eo (s := s) (A := A) hc
    cases s
    · have e : Bm false X = (A : Matrix _ _ K) * Bm false X * (A : Matrix _ _ K)ᵀ := by
        simp only [Ms, Mo, Bool.false_eq_true, if_false] at heo
        rw [heo, Matrix.mul_assoc, invT_mul_transpose, Matrix.mul_one]
      exact alt_eq_zero hA hd hsk e
    · have e : Bm true X = (A : Matrix _ _ K)ᵀ * Bm true X * (A : Matrix _ _ K)ᵀᵀ := by
        simp only [Ms, Mo, if_true] at heo
        rw [Matrix.transpose_transpose, Matrix.mul_assoc, ← heo, ← Matrix.mul_assoc,
          transpose_mul_invT, Matrix.one_mul]
      exact alt_eq_zero (weakReg_transpose hA) hd hsk e
  apply Units.ext
  ext a b
  show X a b = (1 : Matrix (Idx m) (Idx m) K) a b
  by_cases hr : rk m s b ≤ rk m s a
  · have e := hx.2.1 a b hr
    rw [← hX] at e
    rw [e]; simp [Matrix.one_apply]
  · rcases idx_cases s a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases idx_cases s b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    all_goals first
      | (exfalso; apply hr; simp [rk_eI, rk_oI, rk_aI]; done)
      | skip
    · -- e, o
      have := congrFun (congrFun hB i) j
      simp only [Bm, Matrix.of_apply, Matrix.zero_apply] at this
      rw [this]; simp [Matrix.one_apply, eI_ne_oI]
    · -- e, a
      have := congrFun (congrFun hC i) j
      simp only [Cm, Matrix.of_apply, Matrix.zero_apply] at this
      rw [this]; simp [Matrix.one_apply, (aI_ne_eI s j i).symm]
    · -- a, o
      have := congrFun (congrFun hD i) j
      simp only [Dm, Matrix.of_apply, Matrix.zero_apply] at this
      rw [this]; simp [Matrix.one_apply, aI_ne_oI]

/-- **(B) Regularity.** For weakly regular `A`, `x ↦ x Lev(A) x⁻¹ Lev(A)⁻¹` maps `Q^s` onto `Q^s`. -/
theorem regular_Qs_aux [Finite K] (b c : K) (s : Bool) {A : GL (Fin m) K}
    (hA : WeakReg (A : Matrix (Fin m) (Fin m) K)) :
    ∀ w ∈ Qs m K b c s, ∃ x ∈ Qs m K b c s, w = x * lev A * x⁻¹ * (lev A)⁻¹ := by
  let φ : Qs m K b c s → Qs m K b c s := fun x =>
    ⟨x * (lev A * (x : GL (Idx m) K)⁻¹ * (lev A)⁻¹), Subgroup.mul_mem _ x.2
      (Qs_conj b c s A (Subgroup.inv_mem _ x.2))⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 : (x : GL (Idx m) K) * (lev A * (x : GL (Idx m) K)⁻¹ * (lev A)⁻¹) =
        y * (lev A * (y : GL (Idx m) K)⁻¹ * (lev A)⁻¹) := congrArg Subtype.val hxy
    have h2 : ((y : GL (Idx m) K)⁻¹ * x) * lev A = lev A * ((y : GL (Idx m) K)⁻¹ * x) := by
      have h3 : (x : GL (Idx m) K) * lev A * (x : GL (Idx m) K)⁻¹ = y * lev A * (y : GL (Idx m) K)⁻¹ := by
        have := congrArg (· * lev A) h1
        simpa [mul_assoc] using this
      calc ((y : GL (Idx m) K)⁻¹ * x) * lev A
          = (y : GL (Idx m) K)⁻¹ * (x * lev A * (x : GL (Idx m) K)⁻¹) * x := by group
        _ = (y : GL (Idx m) K)⁻¹ * (y * lev A * (y : GL (Idx m) K)⁻¹) * x := by rw [h3]
        _ = lev A * ((y : GL (Idx m) K)⁻¹ * x) := by group
    have h4 := central_trivial b c s hA (Subgroup.mul_mem _ (Subgroup.inv_mem _ y.2) x.2) h2
    exact Subtype.ext (by
      have := inv_mul_eq_one.1 h4
      exact this.symm)
  haveI : Finite (Qs m K b c s) := inferInstance
  have hsurj := Finite.injective_iff_surjective.1 hinj
  intro w hw
  obtain ⟨x, hx⟩ := hsurj ⟨w, hw⟩
  refine ⟨x, x.2, ?_⟩
  have : w = (x : GL (Idx m) K) * (lev A * (x : GL (Idx m) K)⁻¹ * (lev A)⁻¹) :=
    (congrArg Subtype.val hx).symm
  rw [this]; group

end CFSG.LeanEval.Ore.OmegaMinus
