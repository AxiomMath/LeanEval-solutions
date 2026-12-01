module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.SurClasses

/-!
# Auxiliary: coordinates on the group `V` (first row and last column) of `SL_n(K)`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- middle index -/
abbrev Mid (j : Fin n) : Prop := 0 < j.val ∧ j.val + 1 < n

/-- The nilpotent part. -/
@[expose] noncomputable def Nmat (r s : Fin n → K) (z : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (if i.val = 0 ∧ Mid j then r j else 0) + (if j.val + 1 = n ∧ Mid i then s i else 0)
      + (if i.val = 0 ∧ j.val + 1 = n then z else 0)

@[expose] noncomputable def Vmat (r s : Fin n → K) (z : K) : Matrix (Fin n) (Fin n) K :=
  1 + Nmat r s z

theorem Nmat_mul (hn : 2 ≤ n) (r s r' s' : Fin n → K) (z z' : K) :
    Nmat r s z * Nmat r' s' z' =
      Nmat 0 0 (∑ k, if Mid k then r k * s' k else 0) := by
  ext a b
  simp only [Matrix.mul_apply, Nmat, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  have e : ∀ (f : Fin n → Prop) [DecidablePred f] (c : Fin n → K), (∀ x, ¬ f x) → ∑ x,
      (if f x then c x else 0) = 0 := by
    intro f _ c h
    exact Finset.sum_eq_zero fun x _ => if_neg (h x)
  have h4 : ∑ x, (if (b.val + 1 = n ∧ Mid x) ∧ a.val = 0 ∧ Mid x then r x * s' x else 0) =
      if a.val = 0 ∧ b.val + 1 = n then ∑ k, if Mid k then r k * s' k else 0 else 0 := by
    by_cases hab : a.val = 0 ∧ b.val + 1 = n
    · rw [if_pos hab]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : Mid x <;> simp [hx, hab]
    · rw [if_neg hab]
      exact Finset.sum_eq_zero fun x _ => if_neg (by tauto)
  rw [h4]
  generalize (∑ k, if Mid k then r k * s' k else 0) = T
  repeat rw [e _ _ (by intro x; simp only [Mid]; omega)]
  rw [e _ (fun _ => z * z') (by intro x; omega)]
  simp [Nmat]

theorem Nmat_add (r s r' s' : Fin n → K) (z z' : K) :
    Nmat r s z + Nmat r' s' z' = Nmat (r + r') (s + s') (z + z') := by
  ext a b
  simp only [Nmat, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
  split_ifs <;> ring

theorem Vmat_mul (hn : 2 ≤ n) (r s r' s' : Fin n → K) (z z' : K) :
    Vmat r s z * Vmat r' s' z' =
      Vmat (r + r') (s + s') (z + z' + ∑ k, if Mid k then r k * s' k else 0) := by
  have h := Nmat_mul hn r s r' s' z z'
  have e1 : Nmat (r + r') (s + s') (z + z' + ∑ k, if Mid k then r k * s' k else 0) =
      Nmat r s z + Nmat r' s' z' + Nmat 0 0 (∑ k, if Mid k then r k * s' k else 0) := by
    rw [Nmat_add, Nmat_add]; simp
  unfold Vmat
  rw [e1, ← h]
  noncomm_ring

theorem Vmat_det (hn : 2 ≤ n) (r s : Fin n → K) (z : K) : (Vmat r s z).det = 1 := by
  have hup : (Vmat r s z).BlockTriangular id := by
    intro a b hab
    simp only [id] at hab
    simp only [Vmat, Nmat, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    have : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    have h2 : ¬ (a.val = 0 ∧ Mid b) := fun h =>
        by simp only [Mid] at h; have := Fin.lt_def.1 hab; omega
    have h3 : ¬ (b.val + 1 = n ∧ Mid a) := fun h =>
        by simp only [Mid] at h; have := Fin.lt_def.1 hab; omega
    have h4 : ¬ (a.val = 0 ∧ b.val + 1 = n) := fun h => by have := Fin.lt_def.1 hab; omega
    simp [this, h2, h3, h4]
  rw [Matrix.det_of_upperTriangular hup]
  refine Finset.prod_eq_one fun a _ => ?_
  simp only [Vmat, Nmat, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
  have h2 : ¬ (a.val = 0 ∧ Mid a) := fun h => by simp only [Mid] at h; omega
  have h3 : ¬ (a.val + 1 = n ∧ Mid a) := fun h => by simp only [Mid] at h; omega
  have h4 : ¬ (a.val = 0 ∧ a.val + 1 = n) := fun h => by omega
  simp [h2, h3, h4]

variable [Fact (2 ≤ n)]

/-- The element of `SL_n` with first row `(1, r, z)` and last column `(z, s, 1)`. -/
@[expose] noncomputable def Vs (r s : Fin n → K) (z : K) : SL n K :=
  ⟨Vmat r s z, Vmat_det (Fact.out) r s z⟩

theorem Vs_val (r s : Fin n → K) (z : K) :
    ((Vs r s z : SL n K) : Matrix (Fin n) (Fin n) K) = Vmat r s z := rfl

theorem Vs_mul (r s r' s' : Fin n → K) (z z' : K) :
    Vs r s z * Vs r' s' z' = Vs (r + r') (s + s') (z + z' + ∑ k, if Mid k then r k * s' k else 0) :=
        by
  apply Subtype.ext
  exact Vmat_mul (Fact.out) _ _ _ _ _ _

theorem Vs_zero : Vs (0 : Fin n → K) 0 0 = 1 := by
  apply Subtype.ext
  ext a b
  simp [Vs_val, Vmat, Nmat, Matrix.one_apply]

theorem mem_Vgrp_iff {g : SL n K} : g ∈ Vgrp n K ↔
    ∀ i j : Fin n, ¬ (i.val < j.val ∧ (i.val = 0 ∨ j.val + 1 = n)) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  exact mem_patSub

/-- first index -/
@[expose] def f0 (n : ℕ) [Fact (2 ≤ n)] : Fin n := ⟨0, by have := Fact.out (p := 2 ≤ n); omega⟩
/-- last index -/
@[expose] def fl (n : ℕ) [Fact (2 ≤ n)] : Fin n := ⟨n - 1, by have := Fact.out (p := 2 ≤ n); omega⟩

theorem f0_val : (f0 n).val = 0 := rfl
theorem fl_val : (fl n).val = n - 1 := rfl

theorem Vs_apply (r s : Fin n → K) (z : K) (a b : Fin n) :
    ((Vs r s z : SL n K) : Matrix (Fin n) (Fin n) K) a b =
      (1 : Matrix (Fin n) (Fin n) K) a b + ((if a.val = 0 ∧ Mid b then r b else 0)
        + (if b.val + 1 = n ∧ Mid a then s a else 0) +
            (if a.val = 0 ∧ b.val + 1 = n then z else 0)) := by
  rfl

theorem Vs_mem (r s : Fin n → K) (z : K) : Vs r s z ∈ Vgrp n K := by
  rw [mem_Vgrp_iff]
  intro i j h
  rw [Vs_apply]
  have h2 : ¬ (i.val = 0 ∧ Mid j) := fun h' => h ⟨by simp only [Mid] at h'; omega, Or.inl h'.1⟩
  have h3 : ¬ (j.val + 1 = n ∧ Mid i) := fun h' => h ⟨by simp only [Mid] at h'; omega, Or.inr h'.1⟩
  have h4 : ¬ (i.val = 0 ∧ j.val + 1 = n) := fun h' =>
      h ⟨by have := Fact.out (p := 2 ≤ n); omega, Or.inl h'.1⟩
  simp [h2, h3, h4]

/-- coordinates -/
@[expose] def crow (g : SL n K) (j : Fin n) : K := (g : Matrix (Fin n) (Fin n) K) (f0 n) j
@[expose] def ccol (g : SL n K) (i : Fin n) : K := (g : Matrix (Fin n) (Fin n) K) i (fl n)
@[expose] def ccor (g : SL n K) : K := (g : Matrix (Fin n) (Fin n) K) (f0 n) (fl n)

theorem eq_Vs {g : SL n K} (hg : g ∈ Vgrp n K) : g = Vs (crow g) (ccol g) (ccor g) := by
  rw [mem_Vgrp_iff] at hg
  apply Subtype.ext
  ext a b
  rw [Vs_apply]
  have hn2 := Fact.out (p := 2 ≤ n)
  have ea : a.val = 0 → a = f0 n := fun h => Fin.ext h
  have eb : b.val + 1 = n → b = fl n := fun h => Fin.ext (by rw [fl_val]; omega)
  by_cases hP : a.val < b.val ∧ (a.val = 0 ∨ b.val + 1 = n)
  · obtain ⟨hab, h1⟩ := hP
    have hne : a ≠ b := fun h => by subst h; omega
    by_cases h1' : a.val = 0
    · by_cases h2 : b.val + 1 = n
      · have : ¬ Mid b := fun h' => by simp only [Mid] at h'; omega
        have : ¬ Mid a := fun h' => by simp only [Mid] at h'; omega
        rw [if_neg (by tauto), if_neg (by tauto), if_pos ⟨h1', h2⟩]
        simp [hne, ccor, ← ea h1', ← eb h2]
      · have hm : Mid b := by simp only [Mid]; omega
        have : ¬ Mid a := fun h' => by simp only [Mid] at h'; omega
        rw [if_pos ⟨h1', hm⟩, if_neg (by tauto), if_neg (by omega)]
        simp [hne, crow, ← ea h1']
    · have h1 : b.val + 1 = n := by omega
      have hm : Mid a := by simp only [Mid]; omega
      have : ¬ Mid b := fun h' => by simp only [Mid] at h'; omega
      rw [if_neg (by tauto), if_pos ⟨h1, hm⟩, if_neg (by tauto)]
      simp [hne, ccol, ← eb h1]
  · rw [hg a b hP]
    have h2 : ¬ (a.val = 0 ∧ Mid b) := fun h' => hP ⟨by simp only [Mid] at h'; omega, Or.inl h'.1⟩
    have h3 : ¬ (b.val + 1 = n ∧ Mid a) := fun h' =>
        hP ⟨by simp only [Mid] at h'; omega, Or.inr h'.1⟩
    have h4 : ¬ (a.val = 0 ∧ b.val + 1 = n) := fun h' => hP ⟨by omega, Or.inl h'.1⟩
    simp [h2, h3, h4]

theorem Vs_congr {r r' s s' : Fin n → K} {z : K} (hr : ∀ j, Mid j → r j = r' j)
    (hs : ∀ j, Mid j → s j = s' j) : Vs r s z = Vs r' s' z := by
  apply Subtype.ext
  ext a b
  rw [Vs_val, Vs_val]
  simp only [Vmat, Nmat, Matrix.add_apply, Matrix.of_apply]
  by_cases h1 : a.val = 0 ∧ Mid b
  · by_cases h2 : b.val + 1 = n ∧ Mid a
    · simp [h1, h2, hr b h1.2, hs a h2.2]
    · simp [h1, h2, hr b h1.2]
  · by_cases h2 : b.val + 1 = n ∧ Mid a
    · simp [h1, h2, hs a h2.2]
    · simp [h1, h2]

theorem crow_Vs (r s : Fin n → K) (z : K) (j : Fin n) (hj : Mid j) : crow (Vs r s z) j = r j := by
  have hn2 := Fact.out (p := 2 ≤ n)
  have h1 : (f0 n) ≠ j := fun h =>
      by have := congrArg Fin.val h; simp only [Mid, f0_val] at *; omega
  have h2 : ¬ (j.val + 1 = n ∧ Mid (f0 n)) := fun h => by simp only [Mid, f0_val] at h; omega
  have h3 : ¬ ((f0 n).val = 0 ∧ j.val + 1 = n) := fun h => by simp only [Mid] at hj; omega
  unfold crow
  rw [Vs_apply, if_pos ⟨f0_val, hj⟩, if_neg h2, if_neg h3]
  simp [h1]

theorem ccol_Vs (r s : Fin n → K) (z : K) (i : Fin n) (hi : Mid i) : ccol (Vs r s z) i = s i := by
  have hn2 := Fact.out (p := 2 ≤ n)
  have h1 : i ≠ (fl n) := fun h =>
      by have := congrArg Fin.val h; simp only [Mid, fl_val] at *; omega
  have h2 : ¬ ((i).val = 0 ∧ Mid (fl n)) := fun h => by simp only [Mid, fl_val] at h; omega
  have h3 : ¬ (i.val = 0 ∧ (fl n).val + 1 = n) := fun h => by simp only [Mid] at hi; omega
  unfold ccol
  rw [Vs_apply, if_neg h2, if_pos ⟨by rw [fl_val]; omega, hi⟩, if_neg h3]
  simp [h1]

theorem ccor_Vs (r s : Fin n → K) (z : K) : ccor (Vs r s z) = z := by
  have hn2 := Fact.out (p := 2 ≤ n)
  have h1 : (f0 n) ≠ (fl n) := fun h =>
      by have := congrArg Fin.val h; simp only [f0_val, fl_val] at *; omega
  have h2 : ¬ (Mid (fl n)) := fun h => by simp only [Mid, fl_val] at h; omega
  have h3 : ¬ (Mid (f0 n)) := fun h => by simp only [Mid, f0_val] at h; omega
  simp [ccor, Vs_apply, h1, h2, h3, f0_val, fl_val]
  omega

theorem eq_Vs' {g : SL n K} (hg : g ∈ Vgrp n K) (r s : Fin n → K) (z : K)
    (hr : ∀ j, Mid j → crow g j = r j) (hs : ∀ j, Mid j → ccol g j = s j) (hz : ccor g = z) :
    g = Vs r s z := by
  rw [eq_Vs hg, Vs_congr hr hs, hz]

theorem crow_mul {g h : SL n K} (hg : g ∈ Vgrp n K) (hh : h ∈ Vgrp n K) (j : Fin n) (hj : Mid j) :
    crow (g * h) j = crow g j + crow h j := by
  rw [eq_Vs hg, eq_Vs hh, Vs_mul, crow_Vs _ _ _ _ hj, crow_Vs _ _ _ _ hj, crow_Vs _ _ _ _ hj]
  rfl

theorem ccol_mul {g h : SL n K} (hg : g ∈ Vgrp n K) (hh : h ∈ Vgrp n K) (j : Fin n) (hj : Mid j) :
    ccol (g * h) j = ccol g j + ccol h j := by
  rw [eq_Vs hg, eq_Vs hh, Vs_mul, ccol_Vs _ _ _ _ hj, ccol_Vs _ _ _ _ hj, ccol_Vs _ _ _ _ hj]
  rfl

theorem crow_one (j : Fin n) (hj : Mid j) : crow (1 : SL n K) j = 0 := by
  have := crow_Vs (0 : Fin n → K) 0 0 j hj
  rw [Vs_zero] at this; simpa using this

theorem ccol_one (j : Fin n) (hj : Mid j) : ccol (1 : SL n K) j = 0 := by
  have := ccol_Vs (0 : Fin n → K) 0 0 j hj
  rw [Vs_zero] at this; simpa using this

theorem crow_inv {g : SL n K} (hg : g ∈ Vgrp n K) (j : Fin n) (hj : Mid j) :
    crow g⁻¹ j = - crow g j := by
  have h := crow_mul hg (inv_mem hg) j hj
  rw [mul_inv_cancel, crow_one j hj] at h
  linear_combination -h

theorem ccol_inv {g : SL n K} (hg : g ∈ Vgrp n K) (j : Fin n) (hj : Mid j) :
    ccol g⁻¹ j = - ccol g j := by
  have h := ccol_mul hg (inv_mem hg) j hj
  rw [mul_inv_cancel, ccol_one j hj] at h
  linear_combination -h

/-! ### Products over `Fin M` -/

theorem prodFin_succ' {G : Type*} [Group G] {M : ℕ} (x : Fin (M + 1) → G) :
    prodFin x = x 0 * prodFin (fun i : Fin M => x i.succ) := by
  simp [prodFin, List.ofFn_succ]

theorem prodFin_zero' {G : Type*} [Group G] (x : Fin 0 → G) : prodFin x = 1 := by
  simp [prodFin]

theorem prodFin_mem {G : Type*} [Group G] (H : Subgroup G) {M : ℕ} (x : Fin M → G)
    (hx : ∀ k, x k ∈ H) : prodFin x ∈ H := by
  induction M with
  | zero => rw [prodFin_zero']; exact H.one_mem
  | succ M ih => rw [prodFin_succ']; exact H.mul_mem (hx 0) (ih _ fun k => hx _)

theorem crow_prodFin {M : ℕ} (x : Fin M → SL n K) (hx : ∀ k, x k ∈ Vgrp n K) (j : Fin n)
    (hj : Mid j) : crow (prodFin x) j = ∑ k, crow (x k) j := by
  induction M with
  | zero => rw [prodFin_zero', crow_one j hj]; simp
  | succ M ih =>
    rw [prodFin_succ', crow_mul (hx 0) (prodFin_mem _ _ fun k => hx _) j hj,
      ih _ fun k => hx _, Fin.sum_univ_succ]

theorem ccol_prodFin {M : ℕ} (x : Fin M → SL n K) (hx : ∀ k, x k ∈ Vgrp n K) (j : Fin n)
    (hj : Mid j) : ccol (prodFin x) j = ∑ k, ccol (x k) j := by
  induction M with
  | zero => rw [prodFin_zero', ccol_one j hj]; simp
  | succ M ih =>
    rw [prodFin_succ', ccol_mul (hx 0) (prodFin_mem _ _ fun k => hx _) j hj,
      ih _ fun k => hx _, Fin.sum_univ_succ]

theorem prodFin_mul_of_commute {G : Type*} [Group G] {M : ℕ} (A B : Fin M → G)
    (hAB : ∀ k l, Commute (B k) (A l)) (hBB : ∀ k l, Commute (B k) (B l)) :
    prodFin (fun k => A k * B k) = prodFin A * prodFin B := by
  induction M with
  | zero => simp [prodFin_zero']
  | succ M ih =>
    rw [prodFin_succ', prodFin_succ' A, prodFin_succ' B,
      ih (fun k => A k.succ) (fun k => B k.succ) (fun k l => hAB _ _) (fun k l => hBB _ _)]
    have h1 : Commute (B 0) (prodFin fun k : Fin M => A k.succ) := by
      unfold prodFin
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
      exact hAB _ _
    have : B 0 * (prodFin fun k : Fin M => A k.succ) = (prodFin fun k : Fin M => A k.succ) * B 0 :=
      h1.eq
    calc A 0 * B 0 * ((prodFin fun k : Fin M => A k.succ) * prodFin fun k : Fin M => B k.succ)
        = A 0 * (B 0 * (prodFin fun k : Fin M => A k.succ)) * prodFin fun k : Fin M => B k.succ :=
            by
          simp only [mul_assoc]
      _ = _ := by rw [this]; simp only [mul_assoc]

/-! ### The centre of `V` -/

/-- Central elements of `V`. -/
@[expose] noncomputable def cz (a : K) : SL n K := Vs 0 0 a

theorem cz_mem (a : K) : (cz a : SL n K) ∈ Vgrp n K := Vs_mem _ _ _

theorem cz_zero : (cz (0 : K) : SL n K) = 1 := Vs_zero

theorem cz_mul (a b : K) : (cz a : SL n K) * cz b = cz (a + b) := by
  unfold cz; rw [Vs_mul]; simp

theorem cz_comm {g : SL n K} (hg : g ∈ Vgrp n K) (a : K) : cz a * g = g * cz a := by
  rw [eq_Vs hg]; unfold cz; rw [Vs_mul, Vs_mul]; simp [add_comm]

theorem cz_inv (a : K) : (cz a : SL n K)⁻¹ = cz (-a) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [cz_mul]; simp [cz_zero]

theorem crow_cz (a : K) (j : Fin n) (hj : Mid j) : crow (cz a : SL n K) j = 0 := by
  unfold cz; rw [crow_Vs _ _ _ _ hj]; rfl

theorem ccol_cz (a : K) (j : Fin n) (hj : Mid j) : ccol (cz a : SL n K) j = 0 := by
  unfold cz; rw [ccol_Vs _ _ _ _ hj]; rfl

theorem ccor_cz (a : K) : ccor (cz a : SL n K) = a := ccor_Vs _ _ _

theorem prodFin_cz {M : ℕ} (f : Fin M → K) : prodFin (fun k => (cz (f k) : SL n K)) =
    cz (∑ k, f k) := by
  induction M with
  | zero => simp [prodFin_zero', cz_zero]
  | succ M ih =>
    rw [prodFin_succ', ih, Fin.sum_univ_succ, cz_mul]

/-- Generic assembly: coordinates solve the covering problem.  Indices outside `U` are unused:
there `y = 1`, `z = 0`, `m = 0`. -/
theorem cover_of_coords {M : ℕ} (U : Fin M → Prop) (β : Fin M → MulAut (SL n K))
    (hst : ∀ k, U k → ∀ g ∈ Vgrp n K, β k g ∈ Vgrp n K) (m : Fin M → K → K)
    (hcz : ∀ k, U k → ∀ a, β k (cz a) = cz (m k a)) (hm0 : ∀ k, ¬ U k → m k 0 = 0)
    (hcen : ∀ ζ : K, ∃ z : Fin M → K, (∀ k, ¬ U k → z k = 0) ∧ ζ = ∑ k, (m k (z k) - z k))
    (g : SL n K) (hg : g ∈ Vgrp n K) (y : Fin M → SL n K) (hy : ∀ k, y k ∈ Vgrp n K)
    (hy1 : ∀ k, ¬ U k → y k = 1)
    (h1 : ∀ j, Mid j → ∑ k, (crow (β k (y k)) j - crow (y k) j) = crow g j)
    (h2 : ∀ j, Mid j → ∑ k, (ccol (β k (y k)) j - ccol (y k) j) = ccol g j) :
    ∃ x : Fin M → SL n K, (∀ k, x k ∈ Vgrp n K) ∧ g = prodFin fun k => twComm (β k) (x k) := by
  have hβy : ∀ k, β k (y k) ∈ Vgrp n K := by
    intro k
    by_cases hk : U k
    · exact hst k hk _ (hy k)
    · rw [hy1 k hk, map_one]; exact (Vgrp n K).one_mem
  set A : Fin M → SL n K := fun k => twComm (β k) (y k) with hA
  have hAm : ∀ k, A k ∈ Vgrp n K := fun k => (Vgrp n K).mul_mem (inv_mem (hy k)) (hβy k)
  set Q := prodFin A with hQ
  have hQm : Q ∈ Vgrp n K := prodFin_mem _ _ hAm
  have hrow : ∀ j, Mid j → crow Q j = crow g j := by
    intro j hj
    rw [hQ, crow_prodFin A hAm j hj, ← h1 j hj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA]; simp only [twComm]
    rw [crow_mul (inv_mem (hy k)) (hβy k) j hj, crow_inv (hy k) j hj]; ring
  have hcol : ∀ j, Mid j → ccol Q j = ccol g j := by
    intro j hj
    rw [hQ, ccol_prodFin A hAm j hj, ← h2 j hj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA]; simp only [twComm]
    rw [ccol_mul (inv_mem (hy k)) (hβy k) j hj, ccol_inv (hy k) j hj]; ring
  -- `Q⁻¹ g` is central
  have hQg : Q⁻¹ * g ∈ Vgrp n K := (Vgrp n K).mul_mem (inv_mem hQm) hg
  have hcen' : Q⁻¹ * g = cz (ccor (Q⁻¹ * g)) := by
    apply eq_Vs' hQg
    · intro j hj
      rw [crow_mul (inv_mem hQm) hg j hj, crow_inv hQm j hj, hrow j hj]; simp
    · intro j hj
      rw [ccol_mul (inv_mem hQm) hg j hj, ccol_inv hQm j hj, hcol j hj]; simp
    · rfl
  have hgQ : g = Q * cz (ccor (Q⁻¹ * g)) := by rw [← hcen']; simp
  obtain ⟨z, hz0, hz⟩ := hcen (ccor (Q⁻¹ * g))
  refine ⟨fun k => y k * cz (z k), fun k => (Vgrp n K).mul_mem (hy k) (cz_mem _), ?_⟩
  have htw : ∀ k, twComm (β k) (y k * cz (z k)) = A k * cz (m k (z k) - z k) := by
    intro k
    by_cases hk : U k
    · have hc := cz_comm (hAm k) (-z k)
      simp only [hA, twComm] at hc ⊢
      rw [map_mul, hcz k hk, _root_.mul_inv_rev, cz_inv]
      calc cz (-z k) * (y k)⁻¹ * ((β k) (y k) * cz (m k (z k)))
          = (cz (-z k) * ((y k)⁻¹ * (β k) (y k))) * cz (m k (z k)) := by simp only [mul_assoc]
        _ = (((y k)⁻¹ * (β k) (y k)) * cz (-z k)) * cz (m k (z k)) := by rw [hc]
        _ = _ := by rw [mul_assoc, cz_mul]; congr 2; ring
    · have h1' := hy1 k hk
      have h2' := hz0 k hk
      have h3' := hm0 k hk
      simp only [hA, twComm, h1', h2', h3']
      simp [cz_zero]
  have hprod : (prodFin fun k => twComm (β k) (y k * cz (z k))) = Q * cz (ccor (Q⁻¹ * g)) := by
    simp only [htw]
    rw [prodFin_mul_of_commute A (fun k => cz (m k (z k) - z k))
      (fun k l => (cz_comm (hAm l) _ : _)) (fun k l => by
        show cz _ * cz _ = cz _ * cz _
        rw [cz_mul, cz_mul, add_comm])]
    rw [prodFin_cz, ← hz]
  rw [hprod]
  exact hgQ

end NikolovSegal.Quasisimple.LargeField.A
