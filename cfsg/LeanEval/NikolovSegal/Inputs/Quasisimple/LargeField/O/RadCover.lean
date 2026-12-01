module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.RadAct
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.SurVec
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.SurClasses
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# `R⁺` is covered by two `sur` layers (node `om_lf_radcover`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem Rp_prodFin_mem (M₀ : Matrix κ κ K) {S : ℕ} (f : Fin S → GL (OI m κ) K)
    (hf : ∀ i, f i ∈ Rp m M₀) : prodFin f ∈ Rp m M₀ := by
  induction S with
  | zero => simp [prodFin, one_mem]
  | succ S ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    exact mul_mem (hf 0) (ih (fun i => f i.succ) (fun i => hf _))

theorem om_uN_prodFin (M₀ : Matrix κ κ K) {S : ℕ} (f : Fin S → GL (OI m κ) K)
    (hf : ∀ i, f i ∈ Rp m M₀) : uN (prodFin f) = ∑ i, uN (f i) := by
  induction S with
  | zero => simp [prodFin, om_uN_one]
  | succ S ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    rw [om_uN_mul M₀ (hf 0) (Rp_prodFin_mem M₀ (fun i => f i.succ) (fun i => hf _)),
      ih (fun i => f i.succ) (fun i => hf _), Fin.sum_univ_succ]

theorem om_uT_prodFin (M₀ : Matrix κ κ K) {S : ℕ} (f : Fin S → GL (OI m κ) K)
    (hf : ∀ i, f i ∈ Rp m M₀) (hN : ∀ i, uN (f i) = 0) : uT (prodFin f) = ∑ i, uT (f i) := by
  induction S with
  | zero => simp [prodFin, om_uT_one]
  | succ S ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    have hmem := Rp_prodFin_mem M₀ (fun i => f i.succ) (fun i => hf _)
    have hN' : uN (prodFin fun i => f i.succ) = 0 := by
      rw [om_uN_prodFin M₀ _ (fun i => hf _)]
      exact Finset.sum_eq_zero fun i _ => hN _
    rw [om_uT_mul M₀ (hf 0) hmem (hN 0) hN', ih (fun i => f i.succ) (fun i => hf _) (fun i => hN _),
      Fin.sum_univ_succ]

/-- An element of `R⁺` is determined by its `uN` and `uT` blocks. -/
theorem om_Rp_ext (M₀ : Matrix κ κ K) {u v : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (hv : v ∈ Rp m M₀)
    (hN : uN u = uN v) (hT : uT u = uT v) : u = v := by
  apply Units.ext
  rw [(om_Rp_param M₀ hu).2, (om_Rp_param M₀ hv).2, hN, hT]

/-- `δ` at index `0`, `1` elsewhere. -/
@[expose] def stdA (δ : Kˣ) (j : Fin m) : Kˣ := if j.val = 0 then δ else 1

/-- The standard Levi element `diag(κ'² ρ a, H, (κ'² ρ)⁻¹ ν a⁻¹)`, `a = (δ, 1, …, 1)`. -/
@[expose] def stdLev (κ' ρ δ ν : Kˣ) (H : GL κ K) : GL (OI m κ) K :=
  levGL (fun j => κ' ^ 2 * ρ * stdA δ j) (fun j => (κ' ^ 2 * ρ)⁻¹ * (ν * (stdA δ j)⁻¹)) H

/-- The class of a column: index `0` or not. -/
@[expose] def colCls (j : Fin m) : Fin 2 := if j.val = 0 then 0 else 1

theorem stdLev_colformula (M₀ : Matrix κ κ K) (κ' ρ δ ν : Kˣ) (H : GL κ K) (σ : K ≃+* K)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (k : κ) (j : Fin m) :
    uN (omTw (stdLev κ' ρ δ ν H) σ u) k j =
      ((κ' : K) ^ 2 * ρ) * (((if colCls j = 0 then (δ : K) else 1) * ((ν⁻¹ : Kˣ) : K)) *
        ∑ k', (H : Matrix κ κ K) k k' * σ (uN u k' j)) := by
  have := congrFun (congrFun (om_uN_omTw M₀ (fun j => κ' ^ 2 * ρ * stdA δ j)
    (fun j => (κ' ^ 2 * ρ)⁻¹ * (ν * (stdA δ j)⁻¹)) H σ hu) k) j
  rw [stdLev]
  rw [this]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [colCls, stdA]
  by_cases hj : (j : ℕ) = 0 <;> simp [hj, Units.val_inv_eq_inv_val] <;> ring

/-- **Top layer.** `2(d+2)` slots cover `R⁺ / Z`: some product of twisted commutators has any
prescribed `uN`. -/
theorem om_coverN (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ : ℕ,
    ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K)
    (σ : Fin (2 * (Fintype.card κ + 2)) → (K ≃+* K)) (ρ δ ν : Fin (2 * (Fintype.card κ + 2)) → Kˣ)
    (H : Fin (2 * (Fintype.card κ + 2)) → GL κ K),
    (∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rp m M₀ →
      omTw (stdLev κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u ∈ Rp m M₀) →
    ∃ κs : Fin (2 * (Fintype.card κ + 2)) → Kˣ, ∀ N : Matrix κ (Fin m) K,
      ∃ x : Fin (2 * (Fintype.card κ + 2)) → GL (OI m κ) K, (∀ i, x i ∈ Rp m M₀) ∧
        uN (prodFin fun i => (x i)⁻¹ * omTw (stdLev (κs i) (ρ i) (δ i) (ν i) (H i)) (σ i) (x i)) =
            N := by
  obtain ⟨K₀, hsur⟩ := om_sur_vec_classes κ 2 2
  refine ⟨K₀, fun K _ _ hK m M₀ σ ρ δ ν H hpres => ?_⟩
  let P : Fin (2 * (Fintype.card κ + 2)) → Fin 2 → Matrix κ κ K := fun i b =>
    ((ρ i : K) * (if b = 0 then (δ i : K) else 1) * ((ν i)⁻¹ : Kˣ)) • (H i : Matrix κ κ K)
  have hP : ∀ i b, (P i b).det ≠ 0 := by
    intro i b
    simp only [P, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · by_cases hb : b = 0 <;> simp [hb]
    · exact (Matrix.isUnit_iff_isUnit_det _).1 (H i).isUnit |>.ne_zero
  obtain ⟨lam, hlam, hsol⟩ := hsur K hK σ P hP (fun _ _ => 2) (fun _ _ => ⟨two_pos, le_rfl⟩)
  refine ⟨fun i => Units.mk0 (lam i) (hlam i), fun N => ?_⟩
  choose t ht using fun j : Fin m => hsol (colCls j) (fun k => N k j)
  choose x hxR hxN using fun i => om_exists_Rp_N M₀ (Matrix.of fun k j => t j i k)
  refine ⟨x, hxR, ?_⟩
  have hmem : ∀ i, (x i)⁻¹ *
      omTw (stdLev (Units.mk0 (lam i) (hlam i)) (ρ i) (δ i) (ν i) (H i)) (σ i) (x i)
      ∈ Rp m M₀ := fun i => mul_mem (inv_mem (hxR i)) (hpres i _ _ (hxR i))
  rw [om_uN_prodFin M₀ _ hmem]
  ext k j
  rw [Matrix.sum_apply]
  have hj := congrFun (ht j) k
  rw [hj, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [om_uN_mul M₀ (inv_mem (hxR i)) (hpres i _ _ (hxR i)), om_uN_inv M₀ (hxR i), hxN i,
    Matrix.add_apply, Matrix.neg_apply, stdLev_colformula M₀ _ _ _ _ _ _ (hxR i)]
  have hxn : ∀ k', uN (x i) k' j = t j i k' := fun k' => by rw [hxN i]; rfl
  simp only [hxn, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, P, Matrix.smul_mulVec,
    Matrix.mulVec, dotProduct, Units.val_mk0, Finset.mul_sum]
  ring

/-- The class of an off-diagonal entry `(i, j)`: involves index `0` or not. -/
@[expose] def entCls (i j : Fin m) : Fin 2 := if i.val = 0 ∨ j.val = 0 then 0 else 1

theorem stdLev_entformula (M₀ : Matrix κ κ K) (κ' ρ δ ν : Kˣ) (H : GL κ K) (σ : K ≃+* K)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) {i j : Fin m} (hij : i ≠ j) :
    uT (omTw (stdLev κ' ρ δ ν H) σ u) i j =
      ((κ' : K) ^ 4 * ρ ^ 2) * (((if entCls i j = 0 then (δ : K) else 1) * ((ν⁻¹ : Kˣ) : K)) *
        σ (uT u i j)) := by
  have := congrFun (congrFun (om_uT_omTw M₀ (fun j => κ' ^ 2 * ρ * stdA δ j)
    (fun j => (κ' ^ 2 * ρ)⁻¹ * (ν * (stdA δ j)⁻¹)) H σ hu) i) j
  rw [stdLev, this]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [entCls, stdA]
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  all_goals simp [hi, hj, Units.val_inv_eq_inv_val] <;> ring

theorem stdLev_diag0 (M₀ : Matrix κ κ K) (κ' ρ δ ν : Kˣ) (H : GL κ K) (σ : K ≃+* K)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (i : Fin m) (h0 : uT u i i = 0) :
    uT (omTw (stdLev κ' ρ δ ν H) σ u) i i = 0 := by
  have := congrFun (congrFun (om_uT_omTw M₀ (fun j => κ' ^ 2 * ρ * stdA δ j)
    (fun j => (κ' ^ 2 * ρ)⁻¹ * (ν * (stdA δ j)⁻¹)) H σ hu) i) i
  rw [stdLev, this]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, h0]

theorem stdLev_uN0 (M₀ : Matrix κ κ K) (κ' ρ δ ν : Kˣ) (H : GL κ K) (σ : K ≃+* K)
    {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) (h0 : uN u = 0) :
    uN (omTw (stdLev κ' ρ δ ν H) σ u) = 0 := by
  rw [stdLev, om_uN_omTw M₀ _ _ H σ hu, h0]
  simp

/-- **Centre layer.** -/
theorem om_coverT : ∃ K₀ L : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M₀ : Matrix κ κ K)
    (σ : Fin (2 * L) → (K ≃+* K)) (ρ δ ν : Fin (2 * L) → Kˣ) (H : Fin (2 * L) → GL κ K),
    (∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rp m M₀ →
      omTw (stdLev κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u ∈ Rp m M₀) →
    ∃ κs : Fin (2 * L) → Kˣ, ∀ S : Matrix (Fin m) (Fin m) K, IsAltM S →
      ∃ x : Fin (2 * L) → GL (OI m κ) K, (∀ i, x i ∈ Rp m M₀) ∧
        uN (prodFin fun i => (x i)⁻¹ * omTw (stdLev (κs i) (ρ i) (δ i) (ν i) (H i)) (σ i) (x i)) =
            0 ∧
        uT (prodFin fun i => (x i)⁻¹ * omTw (stdLev (κs i) (ρ i) (δ i) (ν i) (H i)) (σ i) (x i)) =
            S := by
  obtain ⟨K₀, L, hsur⟩ := A.sur_classes 2 4
  refine ⟨K₀, L, fun K _ _ hK m κ _ _ M₀ σ ρ δ ν H hpres => ?_⟩
  obtain ⟨lam, hlam, hsol⟩ := hsur K hK σ
    (fun i b => (ρ i : K) ^ 2 * (if b = 0 then (δ i : K) else 1) * ((ν i)⁻¹ : Kˣ))
    (fun i b => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (by by_cases hb : b =
        0 <;> simp [hb])) (Units.ne_zero _))
    (fun _ _ => 4) (fun _ _ => ⟨by norm_num, by norm_num⟩)
  refine ⟨fun i => Units.mk0 (lam i) (hlam i), fun S hS => ?_⟩
  have hch : ∀ p : Fin m × Fin m, ∃ t : Fin (2 * L) → K,
      S p.1 p.2 = ∑ s, (((ρ s : K) ^ 2 * (if entCls p.1 p.2 = 0 then (δ s : K) else 1) *
          ((ν s)⁻¹ : Kˣ)) *
        lam s ^ (4 : ℤ) * σ s (t s) - t s) := fun p => hsol (entCls p.1 p.2) (S p.1 p.2)
  choose T hT using hch
  let Sm : Fin (2 * L) → Matrix (Fin m) (Fin m) K := fun s i j =>
    if i < j then T (i, j) s else if j < i then -T (j, i) s else 0
  have hSalt : ∀ s, IsAltM (Sm s) := by
    intro s
    refine ⟨fun i => by simp [Sm], fun i j => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [Sm, h, not_lt.mpr h.le]
    · subst h; simp [Sm]
    · simp [Sm, h, not_lt.mpr h.le]
  choose x hxR hxN hxT using fun s => om_exists_Rp_T M₀ (hSalt s)
  refine ⟨x, hxR, ?_⟩
  have hωR : ∀ s, omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s) ∈
      Rp m M₀ :=
    fun s => hpres s _ _ (hxR s)
  have hmem : ∀ s, (x s)⁻¹ *
      omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s)
      ∈ Rp m M₀ := fun s => mul_mem (inv_mem (hxR s)) (hωR s)
  have hωN : ∀ s,
      uN (omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s)) = 0 :=
    fun s => stdLev_uN0 M₀ _ _ _ _ _ _ (hxR s) (hxN s)
  have hinvN : ∀ s, uN (x s)⁻¹ = 0 := fun s => by rw [om_uN_inv M₀ (hxR s), hxN s, neg_zero]
  have hfN : ∀ s, uN ((x s)⁻¹ *
      omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s)) = 0 := by
    intro s
    rw [om_uN_mul M₀ (inv_mem (hxR s)) (hωR s), hinvN s, hωN s, add_zero]
  refine ⟨?_, ?_⟩
  · rw [om_uN_prodFin M₀ _ hmem]
    exact Finset.sum_eq_zero fun s _ => hfN s
  · rw [om_uT_prodFin M₀ _ hmem hfN]
    ext i j
    rw [Matrix.sum_apply]
    have hfT : ∀ s, uT ((x s)⁻¹ *
        omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s)) i j =
        -Sm s i j +
            uT (omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s)) i j
                := by
      intro s
      rw [om_uT_mul M₀ (inv_mem (hxR s)) (hωR s) (hinvN s) (hωN s), om_uT_inv M₀ (hxR s) (hxN s),
          hxT s]
      simp
    simp only [hfT]
    have hdiag : ∀ s, (Sm s) i i = 0 := fun s => by simp [Sm]
    by_cases hij : i = j
    · subst hij
      rw [hS.1 i]
      apply Finset.sum_eq_zero
      intro s _
      rw [hdiag s, stdLev_diag0 M₀ _ _ _ _ _ _ (hxR s) i (by rw [hxT s]; exact hdiag s)]
      simp
    · have hform : ∀ s,
        uT (omTw (stdLev (Units.mk0 (lam s) (hlam s)) (ρ s) (δ s) (ν s) (H s)) (σ s) (x s)) i j =
          (lam s) ^ 4 * (ρ s : K) ^ 2 * (((if entCls i j = 0 then (δ s : K) else 1) *
              ((ν s)⁻¹ : Kˣ)) *
            σ s (Sm s i j)) := fun s => by
        rw [stdLev_entformula M₀ _ _ _ _ _ _ (hxR s) hij, hxT s]
        simp
      simp only [hform]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := hT (i, j)
        simp only [zpow_ofNat] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [Sm, hlt]
        split_ifs <;> ring
      · have h1 := hT (j, i)
        simp only [zpow_ofNat] at h1
        have h2 : S i j = -S j i := hS.2 i j
        have hc : entCls i j = entCls j i := by simp [entCls, or_comm]
        rw [h2, h1, ← Finset.sum_neg_distrib, hc]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [Sm, hgt, not_lt.mpr hgt.le, map_neg]
        split_ifs <;> ring

/-- **`R⁺` is covered.** -/
theorem om_coverRp (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ L : ℕ,
    ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K)
    (σ : Fin L → (K ≃+* K)) (ρ δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    (∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rp m M₀ →
      omTw (stdLev κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u ∈ Rp m M₀) →
    ∃ κs : Fin L → Kˣ, ∀ g ∈ Rp m M₀,
      ∃ x : Fin L → GL (OI m κ) K, (∀ i, x i ∈ Rp m M₀) ∧
        g = prodFin fun i => (x i)⁻¹ * omTw (stdLev (κs i) (ρ i) (δ i) (ν i) (H i)) (σ i) (x i) :=
            by
  obtain ⟨K₁, hN⟩ := om_coverN κ
  obtain ⟨K₂, L₂, hT⟩ := om_coverT
  refine ⟨max K₁ K₂, 2 * (Fintype.card κ + 2) + 2 * L₂, fun K _ _ hK m M₀ σ ρ δ ν H hpres => ?_⟩
  obtain ⟨κ₁, h₁⟩ := hN K (lt_of_le_of_lt (le_max_left _ _) hK) m M₀
    (fun i => σ (Fin.castAdd _ i)) (fun i => ρ (Fin.castAdd _ i)) (fun i => δ (Fin.castAdd _ i))
        (fun i => ν (Fin.castAdd _ i))
    (fun i => H (Fin.castAdd _ i)) (fun i => hpres _)
  obtain ⟨κ₂, h₂⟩ := hT K (lt_of_le_of_lt (le_max_right _ _) hK) m κ M₀
    (fun i => σ (Fin.natAdd _ i)) (fun i => ρ (Fin.natAdd _ i)) (fun i => δ (Fin.natAdd _ i)) (fun i
        => ν (Fin.natAdd _ i))
    (fun i => H (Fin.natAdd _ i)) (fun i => hpres _)
  refine ⟨Fin.append κ₁ κ₂, fun g hg => ?_⟩
  obtain ⟨x₁, hx₁R, hx₁⟩ := h₁ (uN g)
  set f₁ : Fin (2 * (Fintype.card κ + 2)) → GL (OI m κ) K := fun i =>
    (x₁ i)⁻¹ * omTw (stdLev (κ₁ i) (ρ (Fin.castAdd _ i)) (δ (Fin.castAdd _ i)) (ν (Fin.castAdd _ i))
      (H (Fin.castAdd _ i))) (σ (Fin.castAdd _ i)) (x₁ i) with hf₁
  have hf₁R : ∀ i, f₁ i ∈ Rp m M₀ := fun i =>
    mul_mem (inv_mem (hx₁R i)) (hpres _ _ _ (hx₁R i))
  have hP₁ : prodFin f₁ ∈ Rp m M₀ := Rp_prodFin_mem M₀ f₁ hf₁R
  have hg₂ : (prodFin f₁)⁻¹ * g ∈ Rp m M₀ := mul_mem (inv_mem hP₁) hg
  have hg₂N : uN ((prodFin f₁)⁻¹ * g) = 0 := by
    rw [om_uN_mul M₀ (inv_mem hP₁) hg, om_uN_inv M₀ hP₁, hx₁]; simp
  obtain ⟨x₂, hx₂R, hx₂N, hx₂T⟩ := h₂ (uT ((prodFin f₁)⁻¹ * g)) (om_uT_alt M₀ hg₂ hg₂N)
  set f₂ : Fin (2 * L₂) → GL (OI m κ) K := fun i =>
    (x₂ i)⁻¹ * omTw (stdLev (κ₂ i) (ρ (Fin.natAdd _ i)) (δ (Fin.natAdd _ i)) (ν (Fin.natAdd _ i))
      (H (Fin.natAdd _ i))) (σ (Fin.natAdd _ i)) (x₂ i) with hf₂
  have hf₂R : ∀ i, f₂ i ∈ Rp m M₀ := fun i =>
    mul_mem (inv_mem (hx₂R i)) (hpres _ _ _ (hx₂R i))
  have hP₂ : prodFin f₂ = (prodFin f₁)⁻¹ * g :=
    om_Rp_ext M₀ (Rp_prodFin_mem M₀ f₂ hf₂R) hg₂ (by rw [hx₂N, hg₂N]) hx₂T
  refine ⟨Fin.append x₁ x₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hx₁R j
    · simpa using hx₂R j
  · have hfun : (fun i : Fin (2 * (Fintype.card κ + 2) + 2 * L₂) =>
        (Fin.append x₁ x₂ i)⁻¹ * omTw (stdLev (Fin.append κ₁ κ₂ i) (ρ i) (δ i) (ν i) (H i)) (σ i)
          (Fin.append x₁ x₂ i)) = Fin.append f₁ f₂ := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [hf₁, hf₂]
    rw [hfun, A.prodFin_append, hP₂]
    simp

end NikolovSegal.Quasisimple.LargeField.O
