module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Basic

/-!
# Unip3 infrastructure: banded matrices, `Dist`, congruence modulo `U_m`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `Dist m A`: the entries of `A` vanish on and below the `(m-1)`-st superdiagonal. -/
@[expose] def Dist (m : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, j.val < i.val + m → A i j = 0

theorem Dist.zero (m : ℕ) : Dist m (0 : Matrix (Fin n) (Fin n) K) := fun _ _ _ => rfl

theorem Dist.add {m : ℕ} {A B : Matrix (Fin n) (Fin n) K} (hA : Dist m A) (hB : Dist m B) :
    Dist m (A + B) := fun i j h => by simp [hA i j h, hB i j h]

theorem Dist.sub {m : ℕ} {A B : Matrix (Fin n) (Fin n) K} (hA : Dist m A) (hB : Dist m B) :
    Dist m (A - B) := fun i j h => by simp [hA i j h, hB i j h]

theorem Dist.neg {m : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : Dist m A) : Dist m (-A) :=
  fun i j h => by simp [hA i j h]

theorem Dist.mono {m m' : ℕ} (h : m' ≤ m) {A : Matrix (Fin n) (Fin n) K} (hA : Dist m A) :
    Dist m' A := fun i j hij => hA i j (by omega)

theorem Dist.mul {a b : ℕ} {A B : Matrix (Fin n) (Fin n) K} (hA : Dist a A) (hB : Dist b B) :
    Dist (a + b) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : l.val < i.val + a
  · rw [hA i l h, zero_mul]
  · rw [hB l j (by omega), mul_zero]

theorem dist_one_sub (g : SL n K) (k : ℕ) :
    g ∈ Ulay n K k ↔ Dist (max k 1) ((g : Matrix (Fin n) (Fin n) K) - 1) := by
  constructor
  · intro hg i j hij
    have hg' : ∀ i j : Fin n, ¬ (i.val + max k 1 ≤ j.val) →
        (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j := hg
    have := hg' i j (by simp only [not_le]; omega)
    simp [this]
  · intro hg
    show ∀ i j : Fin n, ¬ (i.val + max k 1 ≤ j.val) →
        (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j
    intro i j hij
    have := hg i j (by simp only [not_le] at hij; omega)
    exact sub_eq_zero.1 (by simpa using this)

theorem unip_dist (g : SL n K) (hg : g ∈ Uplus n K) :
    Dist 1 ((g : Matrix (Fin n) (Fin n) K) - 1) := by
  have := (dist_one_sub g 1).1 hg
  simpa using this

theorem dist_zero_of_unip (g : SL n K) (hg : g ∈ Uplus n K) :
    Dist 0 (g : Matrix (Fin n) (Fin n) K) := by
  intro i j hij
  have := unip_dist g hg i j (by omega)
  have h1 : (1 : Matrix (Fin n) (Fin n) K) i j = 0 := Matrix.one_apply_ne (by
    intro h; subst h; omega)
  simpa [h1] using this

theorem dist_mul_unip_left {m : ℕ} (g : SL n K) (hg : g ∈ Uplus n K)
    {A : Matrix (Fin n) (Fin n) K} (hA : Dist m A) : Dist m ((g : Matrix (Fin n) (Fin n) K) * A) :=
        by
  have h1 : Dist (1 + m) (((g : Matrix (Fin n) (Fin n) K) - 1) * A) := (unip_dist g hg).mul hA
  have : (g : Matrix (Fin n) (Fin n) K) * A = A + ((g : Matrix (Fin n) (Fin n) K) - 1) * A := by
    rw [sub_mul, one_mul]; abel
  rw [this]
  exact hA.add (h1.mono (by omega))

theorem dist_mul_unip_right {m : ℕ} (g : SL n K) (hg : g ∈ Uplus n K)
    {A : Matrix (Fin n) (Fin n) K} (hA : Dist m A) : Dist m (A * (g : Matrix (Fin n) (Fin n) K)) :=
        by
  have h1 : Dist (m + 1) (A * ((g : Matrix (Fin n) (Fin n) K) - 1)) := hA.mul (unip_dist g hg)
  have : A * (g : Matrix (Fin n) (Fin n) K) = A + A * ((g : Matrix (Fin n) (Fin n) K) - 1) := by
    rw [mul_sub, mul_one]; abel
  rw [this]
  exact hA.add (h1.mono (by omega))

theorem coe_inv_mul (g : SL n K) :
    ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1 := by
  have := congrArg Subtype.val (inv_mul_cancel g)
  rw [Matrix.SpecialLinearGroup.coe_mul] at this
  exact this

theorem coe_mul_inv (g : SL n K) :
    (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) = 1 := by
  have := congrArg Subtype.val (mul_inv_cancel g)
  rw [Matrix.SpecialLinearGroup.coe_mul] at this
  exact this

/-- Congruence modulo `U_m`: `g⁻¹ h ∈ U_m`. -/
@[expose] def Cong (n : ℕ) (K : Type) [Field K] (m : ℕ) (g h : SL n K) : Prop := g⁻¹ *
    h ∈ Ulay n K m

theorem cong_iff_dist {m : ℕ} (hm : 1 ≤ m) {g h : SL n K} (hg : g ∈ Uplus n K) :
    Cong n K m g h ↔ Dist m ((h : Matrix (Fin n) (Fin n) K) - (g : Matrix (Fin n) (Fin n) K)) := by
  unfold Cong
  rw [dist_one_sub, max_eq_left hm]
  have hgi : g⁻¹ ∈ Uplus n K := inv_mem hg
  have e1 : (((g⁻¹ * h : SL n K)) : Matrix (Fin n) (Fin n) K) - 1 =
      ((g⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
          ((h : Matrix (Fin n) (Fin n) K) - (g : Matrix (Fin n) (Fin n) K)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_sub, coe_inv_mul]
  have e2 : (h : Matrix (Fin n) (Fin n) K) - (g : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K) * ((((g⁻¹ * h : SL n K)) : Matrix (Fin n) (Fin n) K) - 1) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_sub, ← mul_assoc, coe_mul_inv, one_mul, mul_one]
  constructor
  · intro H
    rw [e2]; exact dist_mul_unip_left g hg H
  · intro H
    rw [e1]; exact dist_mul_unip_left _ hgi H


/-! ### Band matrices and layer data -/

/-- The band matrix with entry `t a` at `(a, a + k)`. -/
@[expose] def Bmat (n : ℕ) (K : Type) [Field K] (k : ℕ) (t : ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if b.val = a.val + k then t a.val else 0

theorem Bmat_apply (k : ℕ) (t : ℕ → K) (a b : Fin n) :
    Bmat n K k t a b = if b.val = a.val + k then t a.val else 0 := rfl

theorem Bmat_add (k : ℕ) (t t' : ℕ → K) : Bmat n K k (t + t') = Bmat n K k t + Bmat n K k t' := by
  ext a b; simp only [Bmat_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem Bmat_neg (k : ℕ) (t : ℕ → K) : Bmat n K k (-t) = -Bmat n K k t := by
  ext a b; simp only [Bmat_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

theorem Bmat_dist (k : ℕ) (t : ℕ → K) : Dist k (Bmat n K k t) := by
  intro i j h
  rw [Bmat_apply, if_neg (by omega)]

/-- The layer vector: `u3_lay k A a = A a (a + k)` (and `0` out of range). -/
@[expose] def u3_lay (n : ℕ) (K : Type) [Field K] (k : ℕ) (A : Matrix (Fin n) (Fin n) K) (a : ℕ) : K
    :=
  if h : a + k < n then A ⟨a, by omega⟩ ⟨a + k, h⟩ else 0

theorem lay_add (k : ℕ) (A B : Matrix (Fin n) (Fin n) K) :
    u3_lay n K k (A + B) = u3_lay n K k A + u3_lay n K k B := by
  funext a; simp only [u3_lay, Pi.add_apply]; split_ifs <;> simp

theorem lay_sub (k : ℕ) (A B : Matrix (Fin n) (Fin n) K) :
    u3_lay n K k (A - B) = u3_lay n K k A - u3_lay n K k B := by
  funext a; simp only [u3_lay, Pi.sub_apply]; split_ifs <;> simp

theorem lay_zero (k : ℕ) : u3_lay n K k (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  funext a; simp only [u3_lay, Pi.zero_apply]; split_ifs <;> simp

theorem lay_of_dist {k m : ℕ} (hm : k < m) {A : Matrix (Fin n) (Fin n) K} (hA : Dist m A) :
    u3_lay n K k A = 0 := by
  funext a; simp only [u3_lay, Pi.zero_apply]
  split_ifs with h
  · exact hA _ _ (by simp only; omega)
  · rfl

theorem lay_Bmat_self (k : ℕ) (t : ℕ → K) (a : ℕ) (ha : a + k < n) :
    u3_lay n K k (Bmat n K k t) a = t a := by
  simp [u3_lay, Bmat_apply, ha]

theorem lay_Bmat_ne {k k' : ℕ} (h : k ≠ k') (t : ℕ → K) :
    u3_lay n K k (Bmat n K k' t) = 0 := by
  funext a; simp only [u3_lay, Bmat_apply, Pi.zero_apply]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem u3_lay_one {k : ℕ} (hk : 1 ≤ k) : u3_lay n K k (1 : Matrix (Fin n) (Fin n) K) = 0 := by
  funext a; simp only [u3_lay, Pi.zero_apply]
  split_ifs with h
  · exact Matrix.one_apply_ne (by intro h'; rw [Fin.mk.injEq] at h'; omega)
  · rfl

/-- The element `1 + B_k(p) + B_{k+1}(q)` of `U_k`. -/
@[expose] noncomputable def Pel (k : ℕ) (hk : 1 ≤ k) (p q : ℕ → K) : SL n K :=
  ⟨1 + Bmat n K k p + Bmat n K (k + 1) q, by
    have h : (1 + Bmat n K k p + Bmat n K (k + 1) q).BlockTriangular id := by
      intro i j hij
      simp only [id] at hij
      simp only [Matrix.add_apply, Matrix.one_apply, Bmat_apply]
      rw [Fin.lt_def] at hij
      rw [if_neg (Fin.ne_of_gt (Fin.lt_def.2 hij)),
        if_neg (by omega), if_neg (by omega)]
      simp
    rw [Matrix.det_of_upperTriangular h]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [Matrix.one_apply, Bmat_apply]
    omega⟩

theorem Pel_val (k : ℕ) (hk : 1 ≤ k) (p q : ℕ → K) :
    ((Pel k hk p q : SL n K) : Matrix (Fin n) (Fin n) K) = 1 + Bmat n K k p + Bmat n K (k + 1) q :=
        rfl


/-! ### Congruence calculus -/

theorem cong_refl (m : ℕ) (g : SL n K) : Cong n K m g g := by
  unfold Cong; rw [inv_mul_cancel]; exact one_mem _

theorem cong_symm {m : ℕ} {g h : SL n K} (H : Cong n K m g h) : Cong n K m h g := by
  unfold Cong at *
  have := inv_mem H
  simpa using this

theorem cong_trans {m : ℕ} {g h l : SL n K} (H1 : Cong n K m g h) (H2 : Cong n K m h l) :
    Cong n K m g l := by
  unfold Cong at *
  have := mul_mem H1 H2
  simpa [mul_assoc] using this

theorem cong_mul_left {m : ℕ} (g : SL n K) {h h' : SL n K} (H : Cong n K m h h') :
    Cong n K m (g * h) (g * h') := by
  unfold Cong at *
  simpa [mul_assoc] using H

theorem conj_mem_Ulay {m : ℕ} {h : SL n K} (hh : h ∈ Uplus n K) {x : SL n K} (hx : x ∈ Ulay n K m) :
    h⁻¹ * x * h ∈ Ulay n K m := by
  rw [dist_one_sub] at hx ⊢
  have e : (((h⁻¹ * x * h : SL n K)) : Matrix (Fin n) (Fin n) K) - 1 =
      ((h⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) * ((x : Matrix (Fin n) (Fin n) K) - 1) *
        (h : Matrix (Fin n) (Fin n) K) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_sub, sub_mul, mul_one, mul_assoc, coe_inv_mul]
  rw [e]
  exact dist_mul_unip_right _ hh (dist_mul_unip_left _ (inv_mem hh) hx)

theorem cong_mul_right {m : ℕ} {g g' : SL n K} (H : Cong n K m g g') {h : SL n K}
    (hh : h ∈ Uplus n K) : Cong n K m (g * h) (g' * h) := by
  unfold Cong at *
  have := conj_mem_Ulay hh H
  simpa [mul_assoc] using this

theorem cong_mul {m : ℕ} {g g' h h' : SL n K} (H : Cong n K m g g') (H' : Cong n K m h h')
    (hh : h ∈ Uplus n K) : Cong n K m (g * h) (g' * h') :=
  cong_trans (cong_mul_right H hh) (cong_mul_left g' H')

theorem cong_comm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {c d : SL n K} (hc : c ∈ Ulay n K a)
    (hd : d ∈ Ulay n K b) : Cong n K (a + b) (c * d) (d * c) := by
  have hc1 : c ∈ Uplus n K := by
    rw [dist_one_sub] at hc ⊢; simpa using hc.mono (by omega)
  have hcd : c * d ∈ Uplus n K := by
    have hd1 : d ∈ Uplus n K := by
      rw [dist_one_sub] at hd ⊢; simpa using hd.mono (by omega)
    exact mul_mem hc1 hd1
  rw [cong_iff_dist (by omega) hcd]
  rw [dist_one_sub, max_eq_left ha] at hc
  rw [dist_one_sub, max_eq_left hb] at hd
  have e : (((d * c : SL n K)) : Matrix (Fin n) (Fin n) K) -
      ((c * d : SL n K) : Matrix (Fin n) (Fin n) K) =
      ((d : Matrix (Fin n) (Fin n) K) - 1) * ((c : Matrix (Fin n) (Fin n) K) - 1) -
      ((c : Matrix (Fin n) (Fin n) K) - 1) * ((d : Matrix (Fin n) (Fin n) K) - 1) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_sub, sub_mul, mul_one, one_mul]; abel
  rw [e]
  have h1 := hd.mul hc
  have h2 := hc.mul hd
  rw [add_comm] at h1
  exact h1.sub h2

theorem cong_prod_ofFn {m : ℕ} : ∀ (r : ℕ) (f g : Fin r → SL n K), (∀ i, f i ∈ Uplus n K) →
    (∀ i, Cong n K m (f i) (g i)) → Cong n K m (prodFin f) (prodFin g)
  | 0, f, g, _, _ => by simpa [prodFin] using cong_refl m (1 : SL n K)
  | r + 1, f, g, hg, H => by
    simp only [prodFin, List.ofFn_succ, List.prod_cons]
    have ih := cong_prod_ofFn r (fun i => f i.succ) (fun i => g i.succ) (fun i => hg _)
      (fun i => H _)
    exact cong_mul (H 0) ih (Subgroup.list_prod_mem _ (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hg _))


theorem Ulay_mono {m m' : ℕ} (h : m ≤ m') {g : SL n K} (hg : g ∈ Ulay n K m') : g ∈ Ulay n K m := by
  rw [dist_one_sub] at hg ⊢
  exact hg.mono (by omega)

theorem cong_mono {m m' : ℕ} (h : m ≤ m') {g h' : SL n K} (H : Cong n K m' g h') : Cong n K m g h'
    :=
  Ulay_mono h H

theorem uplus_of_ulay {k : ℕ} {g : SL n K} (hg : g ∈ Ulay n K k) : g ∈ Uplus n K := by
  rw [dist_one_sub] at hg ⊢
  simpa using hg.mono (by omega)

theorem prodFin_mem_Ulay {k : ℕ} {r : ℕ} {f : Fin r → SL n K} (hf : ∀ i, f i ∈ Ulay n K k) :
    prodFin f ∈ Ulay n K k :=
  Subgroup.list_prod_mem _ (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hf _)

theorem cong_prod_split {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m ≤ a + b) :
    ∀ (r : ℕ) (c d : Fin r → SL n K), (∀ i, c i ∈ Ulay n K a) → (∀ i, d i ∈ Ulay n K b) →
      Cong n K m (prodFin fun i => c i * d i) (prodFin c * prodFin d)
  | 0, c, d, _, _ => by simpa [prodFin] using cong_refl m (1 : SL n K)
  | r + 1, c, d, hc, hd => by
    simp only [prodFin, List.ofFn_succ, List.prod_cons]
    have ih := cong_prod_split ha hb hm r (fun i => c i.succ) (fun i => d i.succ)
      (fun i => hc _) (fun i => hd _)
    set C := prodFin (fun i : Fin r => c i.succ) with hCdef
    set D := prodFin (fun i : Fin r => d i.succ) with hDdef
    have hC : C ∈ Ulay n K a := prodFin_mem_Ulay (fun i => hc _)
    have hD : D ∈ Uplus n K := uplus_of_ulay (prodFin_mem_Ulay (fun i => hd _))
    have hcomm : Cong n K m (d 0 * C) (C * d 0) :=
      cong_mono hm (cong_symm (cong_comm ha hb hC (hd 0)))
    -- (c0 d0) (prod c' ... ) 
    have s1 : Cong n K m (c 0 * d 0 * prodFin fun i : Fin r => c i.succ * d i.succ)
        (c 0 * d 0 * (C * D)) := cong_mul_left _ ih
    have s2 : Cong n K m (c 0 * d 0 * (C * D)) (c 0 * C * d 0 * D) := by
      have : Cong n K m (c 0 * (d 0 * C) * D) (c 0 * (C * d 0) * D) :=
        cong_mul_right (cong_mul_left _ hcomm) hD
      simpa [mul_assoc] using this
    have := cong_trans s1 s2
    simpa [mul_assoc] using this

/-! ### Layer data -/

/-- Layer data of `g ∈ U_k`: the entries at distance `k` and `k+1`. -/
@[expose] noncomputable def L2 (n : ℕ) (K : Type) [Field K] (k : ℕ) (g : SL n K) :
    (ℕ → K) × (ℕ → K) :=
  (u3_lay n K k ((g : Matrix (Fin n) (Fin n) K) - 1), u3_lay n K (k + 1) ((g : Matrix (Fin n) (Fin
      n) K) - 1))

theorem coe_mul_sub_one (g h : SL n K) :
    ((g * h : SL n K) : Matrix (Fin n) (Fin n) K) - 1 =
      ((g : Matrix (Fin n) (Fin n) K) - 1) + ((h : Matrix (Fin n) (Fin n) K) - 1) +
        ((g : Matrix (Fin n) (Fin n) K) - 1) * ((h : Matrix (Fin n) (Fin n) K) - 1) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, mul_sub, sub_mul, mul_one, one_mul]; abel

theorem L2_mul {k : ℕ} (hk : 2 ≤ k) {g h : SL n K} (hg : g ∈ Ulay n K k) (hh : h ∈ Ulay n K k) :
    L2 n K k (g * h) = L2 n K k g + L2 n K k h := by
  rw [dist_one_sub, max_eq_left (by omega)] at hg hh
  have hp : Dist (k + k) (((g : Matrix (Fin n) (Fin n) K) - 1) * ((h : Matrix (Fin n) (Fin n) K) -
      1)) :=
    hg.mul hh
  unfold L2
  rw [coe_mul_sub_one, lay_add, lay_add, lay_add, lay_add,
    lay_of_dist (by omega : k < k + k) hp, lay_of_dist (by omega : k + 1 < k + k) hp]
  ext a <;> simp

theorem L2_one (k : ℕ) : L2 n K k (1 : SL n K) = 0 := by
  unfold L2; simp [lay_zero]

theorem L2_inv {k : ℕ} (hk : 2 ≤ k) {g : SL n K} (hg : g ∈ Ulay n K k) :
    L2 n K k g⁻¹ = - L2 n K k g := by
  have := L2_mul hk (inv_mem hg) hg
  rw [inv_mul_cancel, L2_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem L2_prod {k : ℕ} (hk : 2 ≤ k) : ∀ (r : ℕ) (f : Fin r → SL n K), (∀ i, f i ∈ Ulay n K k) →
    L2 n K k (prodFin f) = ∑ i, L2 n K k (f i)
  | 0, f, _ => by simp [prodFin, L2_one]
  | r + 1, f, hf => by
    simp only [prodFin, List.ofFn_succ, List.prod_cons]
    have ih := L2_prod hk r (fun i => f i.succ) (fun i => hf _)
    rw [L2_mul hk (hf 0) (prodFin_mem_Ulay (fun i => hf _)), Fin.sum_univ_succ]
    unfold prodFin at ih
    rw [ih]

theorem cong_iff_L2 {k : ℕ} (hk : 2 ≤ k) {g h : SL n K} (hg : g ∈ Ulay n K k) (hh : h ∈ Ulay n K k)
    :
    Cong n K (k + 2) g h ↔ L2 n K k g = L2 n K k h := by
  rw [cong_iff_dist (by omega) (uplus_of_ulay hg)]
  have hg' := hg
  have hh' := hh
  rw [dist_one_sub, max_eq_left (by omega)] at hg' hh'
  have e : (h : Matrix (Fin n) (Fin n) K) - (g : Matrix (Fin n) (Fin n) K) =
      ((h : Matrix (Fin n) (Fin n) K) - 1) - ((g : Matrix (Fin n) (Fin n) K) - 1) := by abel
  rw [e]
  constructor
  · intro H
    unfold L2
    have h1 := lay_of_dist (by omega : k < k + 2) H
    have h2 := lay_of_dist (by omega : k + 1 < k + 2) H
    rw [lay_sub] at h1 h2
    exact Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm
  · intro H
    unfold L2 at H
    obtain ⟨H1, H2⟩ := Prod.ext_iff.1 H
    intro i j hij
    rw [Matrix.sub_apply]
    by_cases h0 : j.val < i.val + k
    · rw [hg' i j h0, hh' i j h0, sub_zero]
    · by_cases h1 : j.val = i.val + k
      · have := congrFun H1 i.val
        simp only [u3_lay, dif_pos (by omega : i.val + k < n)] at this
        have hj : j = ⟨i.val + k, by omega⟩ := Fin.ext h1
        rw [hj, this, sub_self]
      · have h2 : j.val = i.val + (k + 1) := by omega
        have := congrFun H2 i.val
        simp only [u3_lay, dif_pos (by omega : i.val + (k + 1) < n)] at this
        have hj : j = ⟨i.val + (k + 1), by omega⟩ := Fin.ext h2
        rw [hj, this, sub_self]

end NikolovSegal.Quasisimple.LargeField.A
