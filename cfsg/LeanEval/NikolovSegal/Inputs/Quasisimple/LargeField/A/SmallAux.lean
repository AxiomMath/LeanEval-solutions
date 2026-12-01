module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Basic

/-!
# Helpers for `Small.lean`: torus elements of `SL_n`, action of `slStd` on root elements,
the layer coordinates on `U_k`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

variable {n : ℕ} {K : Type} [Field K]

/-- Diagonal element of `SL_n` with prescribed unit entries of product `1`. -/
noncomputable def torusSL (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) : SL n K :=
  ⟨Matrix.diagonal fun i => (a i : K), by rw [Matrix.det_diagonal]; exact h⟩

theorem torusSL_inv_val (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    (((torusSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) := by
  have h1 : (((torusSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
      Matrix.diagonal (fun i => (a i : K)) = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel (torusSL a h))
  calc (((torusSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K)
      = (((torusSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) *
        (Matrix.diagonal (fun i => (a i : K)) * Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K)) := by
        rw [Matrix.diagonal_mul_diagonal]
        have : (fun i => (a i : K) * (((a i)⁻¹ : Kˣ) : K)) = fun _ => 1 := by
          funext i; simp
        rw [this, Matrix.diagonal_one, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem conj_torusSL (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) :
    MulAut.conj (torusSL a h) = slConjD a := by
  ext y : 1
  apply Subtype.ext
  have e : ((slConjD a y : SL n K) : Matrix (Fin n) (Fin n) K) =
      (diagGL a).val * (y : Matrix (Fin n) (Fin n) K) * ((diagGL a)⁻¹).val :=
    by unfold slConjD; exact CatalogueBHigherLinearAction.slConjugation_matrix n K (diagGL a) y
  rw [e]
  have hinv : ((diagGL a)⁻¹ : GL (Fin n) K).val = Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) :=
      rfl
  have hv : (diagGL a).val = Matrix.diagonal fun i => ((a i : Kˣ) : K) := rfl
  rw [hinv, hv]
  show ((torusSL a h * y * (torusSL a h)⁻¹ : SL n K) : Matrix (Fin n) (Fin n) K) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, torusSL_inv_val]
  rfl

theorem conj_torusSL_xr (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (i j : Fin n) (hij : i ≠ j)
    (u : K) :
    MulAut.conj (torusSL a h) (xr i j hij u) = xr i j hij ((a i : K) * ((a j)⁻¹ : Kˣ) * u) := by
  rw [conj_torusSL, slConjD_xr]

/-- the diagonal part of `diag1 t`. -/
def d1 (n : ℕ) (K : Type) [Field K] (t : Kˣ) : Fin n → Kˣ := fun i => if i.val = 0 then t else 1

theorem slStd_zero_xr (t : Kˣ) (σ : K ≃+* K) (i j : Fin n) (hij : i ≠ j) (u : K) :
    slStd n K t σ 0 (xr i j hij u) =
      xr i j hij ((d1 n K t i : K) * ((d1 n K t j)⁻¹ : Kˣ) * σ u) := by
  show slConjD (d1 n K t) (slFld σ (xr i j hij u)) = _
  rw [slFld_xr, slConjD_xr]

theorem act0 (t : Kˣ) (σ : K ≃+* K) (i j : Fin n) (hij : i ≠ j) :
    ∃ μ : K, μ ≠ 0 ∧ ∀ (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (u : K),
      (MulAut.conj (torusSL a h) * slStd n K t σ 0) (xr i j hij u) =
        xr i j hij ((a i : K) * ((a j)⁻¹ : Kˣ) * (μ * σ u)) := by
  refine ⟨(d1 n K t i : K) * ((d1 n K t j)⁻¹ : Kˣ), by simp, fun a h u => ?_⟩
  rw [MulAut.mul_apply, slStd_zero_xr, conj_torusSL_xr]

theorem act1 (t : Kˣ) (σ : K ≃+* K) (i j : Fin n) (hij : i < j) (h' : Fin.rev j ≠ Fin.rev i) :
    ∃ μ : K, μ ≠ 0 ∧ ∀ (a : Fin n → Kˣ) (h : ∏ i, (a i : K) = 1) (u : K),
      (MulAut.conj (torusSL a h * wAnti n K) * slStd n K t σ 1) (xr i j hij.ne u) =
        xr (Fin.rev j) (Fin.rev i) h' ((a (Fin.rev j) : K) * ((a (Fin.rev i))⁻¹ : Kˣ) * (μ * σ u))
            := by
  obtain ⟨s, hs, hsx⟩ := slTau_xr (n := n) (K := K) i j hij
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  refine ⟨s * ((d1 n K t j : K) * ((d1 n K t i)⁻¹ : Kˣ)), by simp [hs0], fun a h u => ?_⟩
  have e1 : slStd n K t σ 1 (xr i j hij.ne u) =
      xr j i hij.ne.symm ((d1 n K t j : K) * ((d1 n K t i)⁻¹ : Kˣ) * (-σ u)) := by
    show slConjD (d1 n K t) (slFld σ (slDual n K (xr i j hij.ne u))) = _
    rw [slDual_xr, slFld_xr, slConjD_xr, map_neg]
  have e2 : ∀ v : K, MulAut.conj (wAnti n K) (xr j i hij.ne.symm v) =
      slTau n K (xr i j hij.ne (-v)) := by
    intro v
    show _ = MulAut.conj (wAnti n K) (slDual n K (xr i j hij.ne (-v)))
    rw [slDual_xr, neg_neg]
  rw [map_mul, MulAut.mul_apply, MulAut.mul_apply, e1, e2, hsx h', conj_torusSL_xr]
  congr 1; ring

/-! ### Layer coordinates -/

/-- The `k`-th superdiagonal of `g` (entry `a` is `g_{a,a+k}`, `0` if out of range). -/
@[expose] noncomputable def crd (n : ℕ) (K : Type) [Field K] (k : ℕ) (g : SL n K) : Fin n → K :=
  fun a => if h : a.val + k < n then (g : Matrix (Fin n) (Fin n) K) a ⟨a.val + k, h⟩ else 0

theorem Ulay_apply_sm {k : ℕ} {g : SL n K} (hg : g ∈ Ulay n K k) (i j : Fin n)
    (h : ¬ (i.val + max k 1 ≤ j.val)) :
    (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j := hg i j h

theorem mem_Ulay_of {k : ℕ} {g : SL n K}
    (hg : ∀ i j : Fin n, ¬ (i.val + max k 1 ≤ j.val) →
      (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j) :
    g ∈ Ulay n K k := hg

theorem Ulay_anti {k l : ℕ} (h : k ≤ l) : Ulay n K l ≤ Ulay n K k := by
  intro g hg
  apply mem_Ulay_of
  intro i j hij
  exact Ulay_apply_sm hg i j (by omega)

theorem crd_one {k : ℕ} (hk : 1 ≤ k) : crd n K k 1 = 0 := by
  funext a
  simp only [crd, Pi.zero_apply]
  split_ifs with h
  · rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne]
    intro e; have := congrArg Fin.val e; simp at this; omega
  · rfl

theorem crd_mul {k : ℕ} (hk : 1 ≤ k) {g h : SL n K} (hg : g ∈ Ulay n K k) (hh : h ∈ Ulay n K k) :
    crd n K k (g * h) = crd n K k g + crd n K k h := by
  funext a
  simp only [crd, Pi.add_apply]
  split_ifs with hab
  · set b : Fin n := ⟨a.val + k, hab⟩ with hb
    have hne : a ≠ b := by intro e; have := congrArg Fin.val e; simp [hb] at this; omega
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_add a b hne]
    · have h1 : (g : Matrix (Fin n) (Fin n) K) a a = 1 := by
        have := Ulay_apply_sm hg a a (by omega); simpa using this
      have h2 : (h : Matrix (Fin n) (Fin n) K) b b = 1 := by
        have := Ulay_apply_sm hh b b (by omega); simpa using this
      rw [h1, h2]; ring
    · intro j _ hj
      by_cases hjb : j.val < b.val
      · have := Ulay_apply_sm hg a j (by simp [hb] at hjb ⊢; omega)
        rw [this, Matrix.one_apply_ne (Ne.symm hj.1)]; simp
      · have hjb' : b.val < j.val := by
          rcases lt_or_eq_of_le (not_lt.1 hjb) with h' | h'
          · exact h'
          · exact absurd (Fin.ext h'.symm) hj.2
        have := Ulay_apply_sm hh j b (by simp [hb] at hjb' ⊢; omega)
        rw [this, Matrix.one_apply_ne hj.2]; simp
    · intro e; exact absurd (Finset.mem_univ _) e
    · intro e; exact absurd (Finset.mem_univ _) e
  · simp

theorem crd_inv {k : ℕ} (hk : 1 ≤ k) {g : SL n K} (hg : g ∈ Ulay n K k) :
    crd n K k g⁻¹ = - crd n K k g := by
  have := crd_mul hk hg (inv_mem hg : g⁻¹ ∈ Ulay n K k)
  rw [mul_inv_cancel, crd_one hk] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem mem_Ulay_succ {k : ℕ} (hk : 1 ≤ k) {g : SL n K} (hg : g ∈ Ulay n K k)
    (h0 : crd n K k g = 0) : g ∈ Ulay n K (k + 1) := by
  apply mem_Ulay_of
  intro i j hij
  by_cases hjk : i.val + k = j.val
  · have := congrFun h0 i
    simp only [crd, Pi.zero_apply] at this
    have hlt : i.val + k < n := by omega
    rw [dif_pos hlt] at this
    have hj : (⟨i.val + k, hlt⟩ : Fin n) = j := Fin.ext hjk
    rw [hj] at this
    rw [this, Matrix.one_apply_ne]
    intro e; have := congrArg Fin.val e; omega
  · exact Ulay_apply_sm hg i j (by omega)

theorem crd_xr {k : ℕ} (a b : Fin n) (hab : a ≠ b) (hb : b.val = a.val + k) (w : K) :
    crd n K k (xr a b hab w) = Pi.single a w := by
  have hk : 1 ≤ k := by
    by_contra hk0
    exact hab (Fin.ext (by omega))
  funext c
  simp only [crd]
  by_cases hc : c = a
  · subst hc
    rw [dif_pos (by omega), xr_apply, Pi.single_eq_same]
    have : (⟨c.val + k, by omega⟩ : Fin n) = b := Fin.ext hb.symm
    rw [this]
    simp [Matrix.one_apply_ne hab]
  · rw [Pi.single_eq_of_ne hc]
    split_ifs with h
    · rw [xr_apply]
      have : ¬ (c = a ∧ (⟨c.val + k, h⟩ : Fin n) = b) := fun e => hc e.1
      simp only [this, if_false, add_zero]
      rw [Matrix.one_apply_ne]
      intro e; have := congrArg Fin.val e; simp at this; omega
    · rfl

theorem list_prod_Ulay {k : ℕ} (hk : 1 ≤ k) (l : List (SL n K)) (hl : ∀ x ∈ l, x ∈ Ulay n K k) :
    l.prod ∈ Ulay n K k ∧ crd n K k l.prod = (l.map (crd n K k)).sum := by
  induction l with
  | nil => simp [crd_one hk]
  | cons x l ih =>
    have h1 := ih (fun y hy => hl y (by simp [hy]))
    have hx := hl x (by simp)
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact ⟨mul_mem hx h1.1, by rw [crd_mul hk hx h1.1, h1.2]⟩

end NikolovSegal.Quasisimple.LargeField.A
