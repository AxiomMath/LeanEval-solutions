module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.SmallAux

/-!
# Gadget for `Small.lean`: one automorphism, one coordinate of a layer of `U₊`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix CFSG.ComponentClassification

/-- Torus weights (table, found by search). -/
@[expose] def wtList : ℕ → ℕ → ℕ → List ℤ
  | 3, 1, 0 => [2, -1, -1]
  | 3, 1, 1 => [1, 1, -2]
  | 3, 2, 0 => [0, 1, -1]
  | 4, 1, 0 => [1, -1, 0, 0]
  | 4, 1, 1 => [-1, 1, 0, 0]
  | 4, 1, 2 => [0, 0, 1, -1]
  | 4, 2, 0 => [1, 0, -1, 0]
  | 4, 2, 1 => [0, 1, 0, -1]
  | 4, 3, 0 => [0, 0, 1, -1]
  | 5, 1, 0 => [0, -1, 1, 0, 0]
  | 5, 1, 1 => [-1, 1, 0, 0, 0]
  | 5, 1, 2 => [0, 0, 0, -1, 1]
  | 5, 1, 3 => [0, 0, -1, 1, 0]
  | 5, 2, 0 => [1, -1, 0, 0, 0]
  | 5, 2, 1 => [-1, 1, 0, 0, 0]
  | 5, 2, 2 => [0, 0, 0, 1, -1]
  | 5, 3, 0 => [0, 0, 1, -1, 0]
  | 5, 3, 1 => [0, 0, 1, 0, -1]
  | 5, 4, 0 => [0, 0, 0, 1, -1]
  | _, _, _ => []

@[expose] def wt (n k c j : ℕ) : ℤ := (wtList n k c).getD j 0

theorem wt_spec : ∀ n, 3 ≤ n → n ≤ 5 → ∀ k, 1 ≤ k → ∀ c, c + k < n →
    (∑ j ∈ Finset.range n, wt n k c j = 0) ∧ 0 < wt n k c c - wt n k c (c + k) ∧
      wt n k c c - wt n k c (c + k) ≤ 3 ∧
      (n - 1 - k - c ≠ c → wt n k c (n - 1 - k - c) = wt n k c (n - 1 - k - c + k)) := by
  intro n h3 h5 k hk c hck
  have hk4 : k < 5 := by omega
  have hc4 : c < 4 := by omega
  interval_cases n <;> interval_cases k <;> interval_cases c <;>
    first | omega | (simp [wt, wtList, Finset.sum_range_succ])

variable {n : ℕ} {K : Type} [Field K]

theorem prod_zpow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (a : Kˣ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, _root_.zpow_add, ih]

/-- The torus `diag(λ^{w_j})` -/
def torusW (n k c : ℕ) (lam : Kˣ) : Fin n → Kˣ := fun j => lam ^ wt n k c j.val

theorem torusW_prod {k c : ℕ} (hs : ∑ j ∈ Finset.range n, wt n k c j = 0) (lam : Kˣ) :
    ∏ j, ((torusW n k c lam j : Kˣ) : K) = 1 := by
  rw [← Units.coe_prod]
  have : ∏ j, torusW n k c lam j = lam ^ (∑ j : Fin n, wt n k c j.val) :=
    prod_zpow_sum Finset.univ (fun j : Fin n => wt n k c j.val) lam
  rw [this, Fin.sum_univ_eq_sum_range (fun j => wt n k c j) n, hs]
  simp

theorem torusW_ratio {k c : ℕ} (lam : Kˣ) (i j : Fin n) (e : ℕ)
    (h : wt n k c i.val - wt n k c j.val = e) :
    ((torusW n k c lam i : Kˣ) : K) * (((torusW n k c lam j)⁻¹ : Kˣ) : K) = (lam : K) ^ e := by
  rw [← Units.val_mul]
  have : torusW n k c lam i * (torusW n k c lam j)⁻¹ = lam ^ (e : ℤ) := by
    unfold torusW
    rw [← _root_.zpow_neg, ← _root_.zpow_add]
    congr 1
  rw [this, zpow_natCast, Units.val_pow_eq_pow_val]

theorem xr_congr {p p' q q' : Fin n} (hp : p = p') (hq : q = q') (h : p ≠ q) (h' : p' ≠ q')
    (w : K) : xr p q h w = xr p' q' h' w := by subst hp; subst hq; rfl

theorem xr_mem_k {k : ℕ} (hk : 1 ≤ k) (p q : Fin n) (h : p ≠ q) (hq : q.val = p.val + k) (w : K) :
    xr p q h w ∈ Ulay n K k :=
  xr_mem_Ulay k p q h (by omega) w

theorem twComm_crd {k : ℕ} (hk : 1 ≤ k) {β : MulAut (SL n K)} {x : SL n K}
    (hx : x ∈ Ulay n K k) (hbx : β x ∈ Ulay n K k) :
    twComm β x ∈ Ulay n K k ∧ crd n K k (twComm β x) = crd n K k (β x) - crd n K k x := by
  refine ⟨mul_mem (inv_mem hx) hbx, ?_⟩
  show crd n K k (x⁻¹ * β x) = _
  rw [crd_mul hk (inv_mem hx) hbx, crd_inv hk hx]; abel

/-- exponent -/
@[expose] def ee (n k c : ℕ) : ℕ := (wt n k c c - wt n k c (c + k)).toNat

theorem ee_spec {k c : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (hk : 1 ≤ k) (hck : c + k < n) :
    ((ee n k c : ℕ) : ℤ) = wt n k c c - wt n k c (c + k) ∧ 0 < ee n k c ∧ ee n k c ≤ 3 := by
  obtain ⟨-, h1, h2, -⟩ := wt_spec n hn3 hn5 k hk c hck
  unfold ee
  omega

/-- The conclusion of the gadget for one automorphism-datum `(t, σ, ε)`. -/
@[expose] def GadgetStmt (n k : ℕ) (K : Type) [Field K] (c : Fin n) (t : Kˣ) (σ : K ≃+* K) (ε : ℕ) :
    Prop :=
  ∃ (ν : K) (φ : K ≃+* K), ν ≠ 0 ∧ ∀ lam : Kˣ, ∃ cc : SL n K, ∀ u : K, ∃ x ∈ Ulay n K k,
    twComm (MulAut.conj cc * slStd n K t σ ε) x ∈ Ulay n K k ∧
    crd n K k (twComm (MulAut.conj cc * slStd n K t σ ε) x) =
      Pi.single c (ν * (lam : K) ^ ee n k c.val * φ u - u)

theorem gadget0 {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (c : Fin n) (hck : c.val + k < n)
    (t : Kˣ) (σ : K ≃+* K) : GadgetStmt n k K c t σ 0 := by
  obtain ⟨hs, -⟩ := wt_spec n hn3 hn5 k hk c.val hck
  obtain ⟨he, -, -⟩ := ee_spec (n := n) (k := k) (c := c.val) hn3 hn5 hk hck
  set Q : Fin n := ⟨c.val + k, hck⟩ with hQ
  have hQv : Q.val = c.val + k := rfl
  have hcQ : c ≠ Q := fun e => by have := congrArg Fin.val e; omega
  obtain ⟨μ, hμ, hact⟩ := act0 t σ c Q hcQ
  refine ⟨μ, σ, hμ, fun lam => ⟨torusSL (torusW n k c.val lam) (torusW_prod hs lam), fun u => ?_⟩⟩
  refine ⟨xr c Q hcQ u, xr_mem_k hk c Q hcQ hQv u, ?_⟩
  have hb := hact (torusW n k c.val lam) (torusW_prod hs lam) u
  rw [torusW_ratio lam c Q (ee n k c.val) (by simpa using he.symm)] at hb
  have h1 := xr_mem_k hk c Q hcQ hQv u
  have h2 := xr_mem_k hk c Q hcQ hQv ((lam : K) ^ ee n k c.val * (μ * σ u))
  obtain ⟨m1, m2⟩ := twComm_crd hk h1 (show _ ∈ Ulay n K k by rw [hb]; exact h2)
  refine ⟨m1, ?_⟩
  rw [m2, hb, crd_xr c Q hcQ hQv, crd_xr c Q hcQ hQv, ← Pi.single_sub]
  congr 1; ring

theorem gadget1 {k : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (c : Fin n) (hck : c.val + k < n)
    (t : Kˣ) (σ : K ≃+* K) : GadgetStmt n k K c t σ 1 := by
  obtain ⟨hs, -, -, hw4⟩ := wt_spec n hn3 hn5 k hk c.val hck
  obtain ⟨he, -, -⟩ := ee_spec (n := n) (k := k) (c := c.val) hn3 hn5 hk hck
  set Q : Fin n := ⟨c.val + k, hck⟩ with hQ
  have hQv : Q.val = c.val + k := rfl
  have hcQ : c ≠ Q := fun e => by have := congrArg Fin.val e; omega
  have hcQ' : c < Q := by rw [Fin.lt_def]; omega
  have hrv1 : (Fin.rev Q).val = n - 1 - (c.val + k) := by rw [Fin.val_rev]; omega
  have hrv2 : (Fin.rev c).val = n - 1 - c.val := by rw [Fin.val_rev]; omega
  have h' : Fin.rev Q ≠ Fin.rev c := fun e => hcQ (Fin.rev_injective e).symm
  obtain ⟨μ₁, hμ₁, hact1⟩ := act1 t σ c Q hcQ' h'
  have hq1 : (Fin.rev c).val = (Fin.rev Q).val + k := by omega
  by_cases hself : Fin.rev Q = c
  · -- self-paired coordinate
    have hi : (Fin.rev Q).val = c.val := by rw [hself]
    refine ⟨μ₁, σ, hμ₁, fun lam => ⟨torusSL (torusW n k c.val lam) (torusW_prod hs lam) * wAnti n K,
      fun u => ?_⟩⟩
    refine ⟨xr c Q hcQ u, xr_mem_k hk c Q hcQ hQv u, ?_⟩
    have hb := hact1 (torusW n k c.val lam) (torusW_prod hs lam) u
    have hj : (Fin.rev c).val = c.val + k := by rw [hq1, hi]
    rw [torusW_ratio lam (Fin.rev Q) (Fin.rev c) (ee n k c.val) (by rw [hi, hj]; omega)] at hb
    have h1 := xr_mem_k hk c Q hcQ hQv u
    have h2 := xr_mem_k hk (Fin.rev Q) (Fin.rev c) h' hq1
      ((lam : K) ^ ee n k c.val * (μ₁ * σ u))
    obtain ⟨m1, m2⟩ := twComm_crd hk h1 (show _ ∈ Ulay n K k by rw [hb]; exact h2)
    refine ⟨m1, ?_⟩
    rw [m2, hb, crd_xr _ _ h' hq1, crd_xr c Q hcQ hQv, hself, ← Pi.single_sub]
    congr 1; ring
  · -- paired coordinates `c` and `rev Q`
    have hne : (Fin.rev Q).val ≠ c.val := fun e => hself (Fin.ext e)
    have hw := hw4 (by omega)
    have hr1 : wt n k c.val (Fin.rev Q).val - wt n k c.val (Fin.rev c).val = ((0 : ℕ) : ℤ) := by
      rw [hrv1, hrv2]
      have e1 : n - 1 - (c.val + k) = n - 1 - k - c.val := by omega
      have e2 : n - 1 - c.val = n - 1 - k - c.val + k := by omega
      rw [e1, e2]; simp only [Nat.cast_zero]; omega
    have hP : Fin.rev Q < Fin.rev c := by rw [Fin.lt_def]; omega
    have h'' : Fin.rev (Fin.rev c) ≠ Fin.rev (Fin.rev Q) := by
      rw [Fin.rev_rev, Fin.rev_rev]; exact hcQ
    obtain ⟨μ₂, hμ₂, hact2⟩ := act1 t σ (Fin.rev Q) (Fin.rev c) hP h''
    have hq2 : (Fin.rev (Fin.rev Q)).val = (Fin.rev (Fin.rev c)).val + k := by
      simp only [Fin.rev_rev, hQv]
    refine ⟨μ₂ * σ μ₁, σ.trans σ, mul_ne_zero hμ₂ (by simpa using hμ₁), fun lam =>
      ⟨torusSL (torusW n k c.val lam) (torusW_prod hs lam) * wAnti n K, fun u => ?_⟩⟩
    set v : K := μ₁ * σ u with hv
    have hb1 := hact1 (torusW n k c.val lam) (torusW_prod hs lam) u
    rw [torusW_ratio lam (Fin.rev Q) (Fin.rev c) 0 hr1, pow_zero, one_mul, ← hv] at hb1
    have hb2 := hact2 (torusW n k c.val lam) (torusW_prod hs lam) v
    rw [torusW_ratio lam (Fin.rev (Fin.rev c)) (Fin.rev (Fin.rev Q)) (ee n k c.val)
      (by rw [Fin.rev_rev, Fin.rev_rev]; simpa using he.symm)] at hb2
    have x1 := xr_mem_k hk c Q hcQ hQv u
    have x2 := xr_mem_k hk (Fin.rev Q) (Fin.rev c) h' hq1 v
    have y1 := xr_mem_k hk (Fin.rev Q) (Fin.rev c) h' hq1 v
    have y2 := xr_mem_k hk (Fin.rev (Fin.rev c)) (Fin.rev (Fin.rev Q)) h'' hq2
      ((lam : K) ^ ee n k c.val * (μ₂ * σ v))
    refine ⟨xr c Q hcQ u * xr (Fin.rev Q) (Fin.rev c) h' v, mul_mem x1 x2, ?_⟩
    have hbx : (MulAut.conj (torusSL (torusW n k c.val lam) (torusW_prod hs lam) * wAnti n K) *
        slStd n K t σ 1) (xr c Q hcQ u * xr (Fin.rev Q) (Fin.rev c) h' v) =
        xr (Fin.rev Q) (Fin.rev c) h' v *
          xr (Fin.rev (Fin.rev c)) (Fin.rev (Fin.rev Q)) h'' ((lam : K) ^ ee n k c.val * (μ₂ * σ v))
              := by
      rw [map_mul, hb1, hb2]
    obtain ⟨m1, m2⟩ := twComm_crd hk (mul_mem x1 x2)
        (show _ ∈ Ulay n K k by rw [hbx]; exact mul_mem y1 y2)
    refine ⟨m1, ?_⟩
    rw [m2, hbx, crd_mul hk y1 y2, crd_mul hk x1 x2, crd_xr _ _ h' hq1, crd_xr _ _ h'' hq2,
      crd_xr c Q hcQ hQv]
    simp only [Fin.rev_rev]
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    by_cases hjc : j = c
    · subst hjc
      have : ¬ (j = Fin.rev Q) := fun e => hself e.symm
      simp [this, hv]
      ring
    · by_cases hjr : j = Fin.rev Q
      · subst hjr; simp [hjc, hv]
      · simp [hjc, hjr]

end NikolovSegal.Quasisimple.LargeField.A
