module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Helpers for `lf-A2` (`Unip12`): layer homomorphisms `U_k → K^n` (k = 1, 2)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- The `k`-th superdiagonal of `g`, as a function on `Fin n` (zero out of range). -/
noncomputable def lay (k : ℕ) (g : SL n K) : Fin n → K := fun i =>
  if h : i.val + k < n then (g : Matrix (Fin n) (Fin n) K) i ⟨i.val + k, h⟩ else 0

theorem Ulay_apply {k : ℕ} {g : SL n K} (hg : g ∈ Ulay n K k) (i j : Fin n)
    (h : j.val < i.val + max k 1) :
    (g : Matrix (Fin n) (Fin n) K) i j = (1 : Matrix (Fin n) (Fin n) K) i j :=
  hg i j (by omega)

theorem lay_mul {k : ℕ} (hk : 1 ≤ k) {a b : SL n K} (ha : a ∈ Ulay n K k) (hb : b ∈ Ulay n K k) :
    lay k (a * b) = lay k a + lay k b := by
  funext i
  simp only [lay, Pi.add_apply]
  split_ifs with h
  · set j : Fin n := ⟨i.val + k, h⟩ with hj
    have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [hj] at this; omega
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_add i j hij]
    · have h1 : (a : Matrix (Fin n) (Fin n) K) i i = 1 := by
        have := Ulay_apply ha i i (by omega); simpa using this
      have h2 : (b : Matrix (Fin n) (Fin n) K) j j = 1 := by
        have := Ulay_apply hb j j (by omega); simpa using this
      rw [h1, h2]; ring
    · intro l _ ⟨hli, hlj⟩
      by_cases hl : l.val < i.val + k
      · have : (a : Matrix (Fin n) (Fin n) K) i l = 0 := by
          have := Ulay_apply ha i l (by omega)
          simpa [Matrix.one_apply, Ne.symm hli] using this
        simp [this]
      · have : (b : Matrix (Fin n) (Fin n) K) l j = 0 := by
          have := Ulay_apply hb l j (by simp [hj]; omega)
          simpa [Matrix.one_apply, hlj] using this
        simp [this]
    · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro hj'; exact absurd (Finset.mem_univ _) hj'
  · simp

theorem lay_one (k : ℕ) (hk : 1 ≤ k) : lay k (1 : SL n K) = 0 := by
  funext i
  simp only [lay, Pi.zero_apply]
  split_ifs with h
  · simp [Matrix.one_apply, Fin.ext_iff]; omega
  · rfl

theorem lay_inv {k : ℕ} (hk : 1 ≤ k) {a : SL n K} (ha : a ∈ Ulay n K k) :
    lay k a⁻¹ = - lay k a := by
  have := lay_mul hk (inv_mem ha) ha
  rw [inv_mul_cancel, lay_one k hk] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem lay_list_prod {k : ℕ} (hk : 1 ≤ k) (l : List (SL n K)) (hl : ∀ x ∈ l, x ∈ Ulay n K k) :
    lay k l.prod = (l.map (lay k)).sum := by
  induction l with
  | nil => simp [lay_one k hk]
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    rw [lay_mul hk (hl a (by simp)) (Subgroup.list_prod_mem _ (fun x hx => hl x (by simp [hx]))),
      ih (fun x hx => hl x (by simp [hx]))]

/-- Kernel of `lay k` on `U_k` is `U_{k+1}`. -/
theorem mem_Ulay_succ_iff {k : ℕ} (hk : 1 ≤ k) {g : SL n K} (hg : g ∈ Ulay n K k) :
    g ∈ Ulay n K (k + 1) ↔ lay k g = 0 := by
  constructor
  · intro h
    funext i
    simp only [lay, Pi.zero_apply]
    split_ifs with hi
    · have := Ulay_apply h i ⟨i.val + k, hi⟩ (by simp)
      simpa [Matrix.one_apply, Fin.ext_iff, show i.val + k ≠ i.val by omega, show k ≠ 0 by omega] using this
    · rfl
  · intro h i j hij
    have hij' : ¬ (i.val + max k 1 ≤ j.val) ∨ j.val = i.val + k := by omega
    rcases hij' with h1 | h1
    · exact hg i j h1
    · have hi : i.val + k < n := h1 ▸ j.isLt
      have := congrFun h i
      simp only [lay, Pi.zero_apply, dif_pos hi] at this
      have hj : (⟨i.val + k, hi⟩ : Fin n) = j := Fin.ext h1.symm
      rw [hj] at this
      rw [this]
      simp [Matrix.one_apply, Fin.ext_iff]; omega

theorem lay_xr {k : ℕ} (a b : Fin n) (h : a ≠ b) (hb : b.val = a.val + k) (t : K) :
    lay k (xr a b h t) = Pi.single a t := by
  funext i
  simp only [lay]
  split_ifs with hi
  · rw [xr_apply]
    by_cases hia : i = a
    · subst hia
      have : (⟨i.val + k, hi⟩ : Fin n) = b := Fin.ext (by simp [hb])
      simp [this, Matrix.one_apply, h]
    · have : ¬ (i = a ∧ (⟨i.val + k, hi⟩ : Fin n) = b) := fun e => hia e.1
      simp only [this, if_false, add_zero, Matrix.one_apply, Pi.single_apply, hia]
      simp [Fin.ext_iff]
      omega
  · simp only [Pi.single_apply]
    split_ifs with e
    · subst e; have := b.isLt; omega
    · rfl

/-! ### Products of root elements on the `k`-th superdiagonal -/

/-- The `i`-th factor of `xprod`. -/
noncomputable def xfac (k : ℕ) (t : Fin n → K) (i : Fin n) : SL n K :=
  if h : 0 < k ∧ i.val + k < n then
    xr i ⟨i.val + k, h.2⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega) (t i)
  else 1

/-- `∏ᵢ x_{i,i+k}(tᵢ)`. -/
noncomputable def xprod (k : ℕ) (t : Fin n → K) : SL n K :=
  (List.ofFn (xfac k t)).prod

theorem xfac_mem {k : ℕ} (hk : 1 ≤ k) (t : Fin n → K) (i : Fin n) : xfac k t i ∈ Ulay n K k := by
  unfold xfac
  split_ifs with h
  · exact xr_mem_Ulay k _ _ _ (by simp; omega) _
  · exact one_mem _

theorem xprod_mem {k : ℕ} (hk : 1 ≤ k) (t : Fin n → K) : xprod k t ∈ Ulay n K k := by
  unfold xprod
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact xfac_mem hk t i

theorem lay_xfac {k : ℕ} (hk : 1 ≤ k) (t : Fin n → K) (i : Fin n) :
    lay k (xfac k t i) = if i.val + k < n then Pi.single i (t i) else 0 := by
  unfold xfac
  by_cases h : i.val + k < n
  · rw [dif_pos ⟨by omega, h⟩, if_pos h]
    exact lay_xr _ _ _ rfl _
  · rw [dif_neg (by omega), if_neg h]
    exact lay_one k hk

/-- `lay` of the image of `xprod` under an automorphism preserving `U_k`. -/
theorem lay_map_xprod {k : ℕ} (hk : 1 ≤ k) (γ : MulAut (SL n K))
    (hγ : ∀ x ∈ Ulay n K k, γ x ∈ Ulay n K k) (t : Fin n → K) :
    lay k (γ (xprod k t)) = ∑ i, lay k (γ (xfac k t i)) := by
  unfold xprod
  rw [map_list_prod, lay_list_prod hk]
  · rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact hγ _ (xfac_mem hk t i)

theorem lay_xprod {k : ℕ} (hk : 1 ≤ k) (t : Fin n → K) :
    lay k (xprod k t) = fun i => if i.val + k < n then t i else 0 := by
  have := lay_map_xprod hk (1 : MulAut (SL n K)) (fun x hx => hx) t
  simp only [MulAut.one_apply] at this
  rw [this]
  funext m
  simp only [lay_xfac hk, Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · by_cases h : m.val + k < n <;> simp [h]
  · intro b _ hb; by_cases h : b.val + k < n <;> simp [h, Pi.single_apply, hb.symm]
  · simp

/-! ### Diagonal conjugation with prescribed root values -/

theorem exists_eta {k : ℕ} (hk : 1 ≤ k) (r : Fin n → Kˣ) :
    ∃ η : Fin n → Kˣ, ∀ i j : Fin n, j.val = i.val + k → η i * (η j)⁻¹ = r i := by
  classical
  let r' : ℕ → Kˣ := fun m => if h : m < n then r ⟨m, h⟩ else 1
  let f : ℕ → Kˣ := fun i => ∏ m ∈ Finset.range (i / k), (r' (i % k + k * m))⁻¹
  refine ⟨fun i => f i.val, fun i j hj => ?_⟩
  have h1 : j.val / k = i.val / k + 1 := by
    rw [hj, Nat.add_div_right _ (by omega)]
  have h2 : j.val % k = i.val % k := by rw [hj, Nat.add_mod_right]
  have h3 : i.val % k + k * (i.val / k) = i.val := Nat.mod_add_div _ _
  show f i.val * (f j.val)⁻¹ = r i
  simp only [f, h1, h2, Finset.prod_range_succ, h3, r', dif_pos i.isLt]
  simp

/-- The automorphism `conj(diag η) · σ · τ^ε`. -/
@[expose] noncomputable def bet (η : Fin n → Kˣ) (σ : K ≃+* K) (ε : ℕ) : MulAut (SL n K) :=
  slConjD η * (slFld σ * slTau n K ^ ε)

theorem bet_mem_Ulay (η : Fin n → Kˣ) (σ : K ≃+* K) (ε e k : ℕ) :
    ∀ x ∈ Ulay n K k, (bet η σ ε ^ e) x ∈ Ulay n K k := by
  apply pow_mem_of_inv
  intro x hx
  have hτ : ∀ e : ℕ, ∀ x ∈ Ulay n K k, (slTau n K ^ e) x ∈ Ulay n K k :=
    pow_mem_of_inv _ _ (slTau_mem_Ulay k)
  show slConjD η (slFld σ ((slTau n K ^ ε) x)) ∈ _
  exact slConjD_mem_Ulay _ _ _ (slFld_mem_Ulay _ _ _ (hτ ε x hx))

/-! ### Action of `bet` on root elements -/

/-- Signs of `τ` on the roots `x_{i,i+k}`, independent of `t`. -/
theorem tau_root_total {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Fin n → K, ∀ i : Fin n, S i * S i = 1 ∧ ∀ (h : i.val + k < n) (a b : Fin n) (hab : a ≠ b),
      a.val = n - k - 1 - i.val → b.val = n - 1 - i.val → ∀ t : K,
      slTau n K (xr i ⟨i.val + k, h⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega) t)
        = xr a b hab (S i * t) := by
  classical
  have : ∀ i : Fin n, ∃ s : K, s * s = 1 ∧ ∀ (h : i.val + k < n) (a b : Fin n) (hab : a ≠ b),
      a.val = n - k - 1 - i.val → b.val = n - 1 - i.val → ∀ t : K,
      slTau n K (xr i ⟨i.val + k, h⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega) t)
        = xr a b hab (s * t) := by
    intro i
    by_cases h : i.val + k < n
    · have hlt : i < (⟨i.val + k, h⟩ : Fin n) := by simp [Fin.lt_def]; omega
      obtain ⟨s, hs, hs'⟩ := slTau_xr (K := K) i ⟨i.val + k, h⟩ hlt
      refine ⟨s, hs, fun _ a b hab ha hb t => ?_⟩
      have h1 : Fin.rev (⟨i.val + k, h⟩ : Fin n) = a := Fin.ext (by simp [Fin.val_rev]; omega)
      have h2 : Fin.rev i = b := Fin.ext (by simp [Fin.val_rev]; omega)
      subst h1; subst h2
      exact hs' hab t
    · exact ⟨1, by simp, fun h' => absurd h' h⟩
  choose S hS using this
  exact ⟨S, hS⟩

theorem bet_xr0 (η : Fin n → Kˣ) (σ : K ≃+* K) (i j : Fin n) (h : i ≠ j) (t : K) :
    bet η σ 0 (xr i j h t) = xr i j h ((η i : K) * ((η j)⁻¹ : Kˣ) * σ t) := by
  simp [bet, slFld_xr, slConjD_xr]

theorem bet_xr1 (η : Fin n → Kˣ) (σ : K ≃+* K) (i j a b : Fin n) (h : i ≠ j) (hab : a ≠ b) (s t : K)
    (hτ : slTau n K (xr i j h t) = xr a b hab (s * t)) :
    bet η σ 1 (xr i j h t) = xr a b hab ((η a : K) * ((η b)⁻¹ : Kˣ) * σ (s * t)) := by
  simp [bet, hτ, slFld_xr, slConjD_xr]

theorem xfac_zero {k : ℕ} (t : Fin n → K) (i : Fin n) (ht : t i = 0) : xfac k t i = 1 := by
  unfold xfac
  split_ifs with h
  · simp only [ht]; exact xr_zero _ _ _
  · rfl

theorem pkg_of_local {k : ℕ} (hk : 1 ≤ k) (C : Fin n → Prop) [DecidablePred C]
    (γ : MulAut (SL n K)) (hγ : ∀ x ∈ Ulay n K k, γ x ∈ Ulay n K k) (φ : K ≃+* K) (lam : K)
    (hloc : ∀ i, C i → ∀ t : Fin n → K, lay k (γ (xfac k t i)) = Pi.single i (lam * φ (t i)))
    (t : Fin n → K) (ht : ∀ i, ¬ C i → t i = 0) :
    lay k (γ (xprod k t)) = fun i => if C i then lam * φ (t i) else 0 := by
  classical
  rw [lay_map_xprod hk γ hγ]
  funext m
  rw [Finset.sum_apply]
  have hz : ∀ b, ¬ C b → lay k (γ (xfac k t b)) = 0 := by
    intro b hb
    rw [xfac_zero t b (ht b hb), map_one, lay_one k hk]
  rw [Finset.sum_eq_single m]
  · by_cases hm : C m
    · rw [if_pos hm, hloc m hm]; simp
    · rw [if_neg hm, hz m hm]; rfl
  · intro b _ hb
    by_cases hC : C b
    · rw [hloc b hC]; simp [Pi.single_apply, hb.symm]
    · rw [hz b hC]; rfl
  · simp

theorem loc0 {k : ℕ} (hk : 1 ≤ k) (C : Fin n → Prop) [DecidablePred C]
    (hCr : ∀ i, C i → i.val + k < n) (σ : K ≃+* K) (lam : K) (hlam : lam ≠ 0) :
    ∃ η : Fin n → Kˣ, ∀ i, C i → ∀ t : Fin n → K,
      lay k ((bet η σ 0 ^ 1) (xfac k t i)) = Pi.single i (lam * σ (t i)) := by
  obtain ⟨η, hη⟩ := exists_eta hk (fun m => if C m then Units.mk0 lam hlam else 1)
  refine ⟨η, fun i hi t => ?_⟩
  have h := hCr i hi
  unfold xfac
  rw [dif_pos ⟨by omega, h⟩, pow_one, bet_xr0]
  have h2 := congrArg Units.val (hη i ⟨i.val + k, h⟩ rfl)
  simp only [if_pos hi, Units.val_mul, Units.val_mk0] at h2
  rw [h2]
  exact lay_xr _ _ _ rfl _

theorem loc1self {k : ℕ} (hk : 1 ≤ k) (C : Fin n → Prop) [DecidablePred C]
    (hCr : ∀ i, C i → i.val + k < n) (hself : ∀ i, C i → 2 * i.val + k + 1 = n)
    (σ : K ≃+* K) (lam : K) (hlam : lam ≠ 0) :
    ∃ η : Fin n → Kˣ, ∀ i, C i → ∀ t : Fin n → K,
      lay k ((bet η σ 1 ^ 1) (xfac k t i)) = Pi.single i (lam * σ (t i)) := by
  obtain ⟨S, hS⟩ := tau_root_total (n := n) (K := K) hk
  have hS0 : ∀ i, S i ≠ 0 := fun i h0 => by have := (hS i).1; rw [h0] at this; simp at this
  obtain ⟨η, hη⟩ := exists_eta hk
    (fun m => if C m then Units.mk0 (lam * (σ (S m))⁻¹) (mul_ne_zero hlam (inv_ne_zero
      ((map_ne_zero σ).2 (hS0 m)))) else 1)
  refine ⟨η, fun i hi t => ?_⟩
  have h := hCr i hi
  have h2 := congrArg Units.val (hη i ⟨i.val + k, h⟩ rfl)
  simp only [if_pos hi, Units.val_mul, Units.val_mk0] at h2
  have hn := hself i hi
  have hij : i ≠ (⟨i.val + k, h⟩ : Fin n) := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hτ := (hS i).2 h i ⟨i.val + k, h⟩ hij (by omega) (by simp; omega) (t i)
  unfold xfac
  rw [dif_pos ⟨by omega, h⟩, pow_one, bet_xr1 η σ _ _ i _ _ hij (S i) _ hτ, h2]
  have : lam * (σ (S i))⁻¹ * σ (S i * t i) = lam * σ (t i) := by
    rw [map_mul]; field_simp [(map_ne_zero σ).2 (hS0 i)]
  rw [this]
  exact lay_xr _ _ _ rfl _

theorem loc1pair {k : ℕ} (hk : 1 ≤ k) (C : Fin n → Prop) [DecidablePred C]
    (hCr : ∀ i, C i → i.val + k < n)
    (hpair : ∀ i j : Fin n, C i → i.val + j.val + k + 1 = n → ¬ C j)
    (σ : K ≃+* K) (lam : K) (hlam : lam ≠ 0) :
    ∃ η : Fin n → Kˣ, ∀ i, C i → ∀ t : Fin n → K,
      lay k ((bet η σ 1 ^ 2) (xfac k t i)) = Pi.single i (lam * σ (σ (t i))) := by
  obtain ⟨S, hS⟩ := tau_root_total (n := n) (K := K) hk
  have hS0 : ∀ i, S i ≠ 0 := fun i h0 => by have := (hS i).1; rw [h0] at this; simp at this
  let ρ' : Fin n → Fin n := fun m => ⟨n - k - 1 - m.val, by have := m.isLt; omega⟩
  have hnz : ∀ m : Fin n, lam * (σ (S (ρ' m)) * σ (σ (S m)))⁻¹ ≠ 0 := fun m =>
    mul_ne_zero hlam (inv_ne_zero (mul_ne_zero ((map_ne_zero σ).2 (hS0 _))
      ((map_ne_zero σ).2 ((map_ne_zero σ).2 (hS0 _)))))
  obtain ⟨η, hη⟩ := exists_eta hk
    (fun m => if C m then Units.mk0 (lam * (σ (S (ρ' m)) * σ (σ (S m)))⁻¹) (hnz m) else 1)
  refine ⟨η, fun i hi t => ?_⟩
  have h := hCr i hi
  set a : Fin n := ρ' i with ha
  have hav : a.val = n - k - 1 - i.val := rfl
  have hCa : ¬ C a := hpair i a hi (by omega)
  have h' : a.val + k < n := by omega
  have hij : i ≠ (⟨i.val + k, h⟩ : Fin n) := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hab : a ≠ (⟨a.val + k, h'⟩ : Fin n) := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have hτ1 := (hS i).2 h a ⟨a.val + k, h'⟩ hab hav (by simp; omega) (t i)
  have hτ2 := (hS a).2 h' i ⟨i.val + k, h⟩ hij (by omega) (by simp; omega)
  have e1 := congrArg Units.val (hη i ⟨i.val + k, h⟩ rfl)
  have e2 := congrArg Units.val (hη a ⟨a.val + k, h'⟩ rfl)
  simp only [if_pos hi, if_neg hCa, Units.val_mul, Units.val_mk0, Units.val_one] at e1 e2
  unfold xfac
  rw [dif_pos ⟨by omega, h⟩, pow_two, MulAut.mul_apply,
    bet_xr1 η σ _ _ a _ hij hab (S i) _ hτ1,
    bet_xr1 η σ a _ i _ hab hij (S a) _ (hτ2 _), e1, e2]
  have : lam * (σ (S a) * σ (σ (S i)))⁻¹ * σ (S a * (1 * σ (S i * t i))) = lam * σ (σ (t i)) := by
    simp only [map_mul, one_mul]
    have := (map_ne_zero σ).2 (hS0 a)
    have := (map_ne_zero σ).2 ((map_ne_zero σ).2 (hS0 i))
    field_simp
  rw [this]
  exact lay_xr _ _ _ rfl _

theorem pkg {k : ℕ} (hk : 1 ≤ k) (C : Fin n → Prop) [DecidablePred C]
    (hCr : ∀ i, C i → i.val + k < n)
    (hCp : (∀ i j : Fin n, C i → i.val + j.val + k + 1 = n → ¬ C j) ∨
      (∀ i, C i → 2 * i.val + k + 1 = n))
    (σ : K ≃+* K) (ε : ℕ) (hε : ε ≤ 1) :
    ∃ (e : ℕ) (φ : K ≃+* K), ∀ lam : K, lam ≠ 0 → ∃ η : Fin n → Kˣ,
      ∀ i, C i → ∀ t : Fin n → K,
        lay k ((bet η σ ε ^ e) (xfac k t i)) = Pi.single i (lam * φ (t i)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hε with rfl | rfl
  · exact ⟨1, σ, fun lam hl => loc0 hk C hCr σ lam hl⟩
  · by_cases hself : ∀ i, C i → 2 * i.val + k + 1 = n
    · exact ⟨1, σ, fun lam hl => loc1self hk C hCr hself σ lam hl⟩
    · have hpair := hCp.resolve_right hself
      exact ⟨2, σ.trans σ, fun lam hl => loc1pair hk C hCr hpair σ lam hl⟩

/-- The three classes of coordinates of the `k`-th superdiagonal (lower half, upper half,
middle) under the reversal `i ↦ n-1-k-i`. -/
def cls (n k : ℕ) (c : Fin 3) (i : Fin n) : Prop :=
  (c.val = 0 ∧ 2 * i.val + k + 1 < n) ∨ (c.val = 1 ∧ n < 2 * i.val + k + 1 ∧ i.val + k < n) ∨
    (c.val = 2 ∧ 2 * i.val + k + 1 = n)

theorem cls_range {k : ℕ} {c : Fin 3} {i : Fin n} (h : cls n k c i) : i.val + k < n := by
  unfold cls at h; omega

theorem cls_exists {k : ℕ} {i : Fin n} (h : i.val + k < n) : ∃ c, cls n k c i := by
  unfold cls
  by_cases h0 : 2 * i.val + k + 1 < n
  · exact ⟨0, Or.inl ⟨rfl, h0⟩⟩
  · by_cases h1 : n < 2 * i.val + k + 1
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, h1, h⟩)⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩

theorem cls_unique {k : ℕ} {c c' : Fin 3} {i : Fin n} (h : cls n k c i) (h' : cls n k c' i) :
    c = c' := by
  unfold cls at h h'
  apply Fin.ext
  omega

theorem cls_pair (k : ℕ) (c : Fin 3) :
    (∀ i j : Fin n, cls n k c i → i.val + j.val + k + 1 = n → ¬ cls n k c j) ∨
      (∀ i, cls n k c i → 2 * i.val + k + 1 = n) := by
  by_cases h2 : c.val = 2
  · right; intro i hi; unfold cls at hi; omega
  · left; intro i j hi hij hj; unfold cls at hi hj; omega

theorem lay_twComm {k : ℕ} (hk : 1 ≤ k) (γ : MulAut (SL n K)) (hγ : ∀ x ∈ Ulay n K k, γ x ∈ Ulay n K k)
    {x : SL n K} (hx : x ∈ Ulay n K k) :
    lay k (twComm γ x) = - lay k x + lay k (γ x) := by
  show lay k (x⁻¹ * γ x) = _
  rw [lay_mul hk (inv_mem hx) (hγ x hx), lay_inv hk hx]

theorem core [Finite K] {k : ℕ} (hk : 1 ≤ k) (hK : 2 < Nat.card K)
    (σ : Fin 3 × Fin 3 → K ≃+* K) (ε : Fin 3 × Fin 3 → ℕ) (hε : ∀ p, ε p ≤ 1) :
    ∃ (η : Fin 3 × Fin 3 → Fin n → Kˣ) (e : Fin 3 × Fin 3 → ℕ), ∀ g ∈ Ulay n K k,
      ∃ x : Fin 3 × Fin 3 → SL n K, (∀ p, x p ∈ Ulay n K k) ∧
        ∑ p, lay k (twComm (bet (η p) (σ p) (ε p) ^ e p) (x p)) = lay k g := by
  classical
  choose e φ hpkg using fun p : Fin 3 × Fin 3 =>
    pkg hk (cls n k p.1) (fun i => cls_range) (cls_pair k p.1) (σ p) (ε p) (hε p)
  have hsur : ∀ c : Fin 3, ∃ lam : Fin 3 → K, (∀ j, lam j ≠ 0) ∧ ∀ y : K, ∃ t : Fin 3 → K,
      y = ∑ j, (1 * lam j ^ 1 * φ (c, j) (t j) - t j) := fun c =>
    sur_a (M := 3) (c := 1) (by norm_num) (by omega) (fun j => φ (c, j)) (fun _ => 1)
      (fun _ => one_ne_zero) (fun _ => 1) (fun _ => ⟨one_pos, le_rfl⟩)
  choose lam hlam hlamsur using hsur
  choose η hη using fun p : Fin 3 × Fin 3 => hpkg p (lam p.1 p.2) (hlam p.1 p.2)
  refine ⟨η, e, fun g hg => ?_⟩
  choose T hT using fun (c : Fin 3) (m : Fin n) => hlamsur c (lay k g m)
  let tt : Fin 3 × Fin 3 → Fin n → K := fun p m => if cls n k p.1 m then T p.1 m p.2 else 0
  have htt : ∀ p i, ¬ cls n k p.1 i → tt p i = 0 := fun p i h => by simp [tt, h]
  refine ⟨fun p => xprod k (tt p), fun p => xprod_mem hk _, ?_⟩
  have hl : ∀ p, lay k (twComm (bet (η p) (σ p) (ε p) ^ e p) (xprod k (tt p))) =
      fun m => (if cls n k p.1 m then lam p.1 p.2 * φ p (tt p m) - tt p m else 0) := by
    intro p
    have hγ := bet_mem_Ulay (η p) (σ p) (ε p) (e p) k
    rw [lay_twComm hk _ hγ (xprod_mem hk _), lay_xprod hk,
      pkg_of_local hk (cls n k p.1) _ hγ (φ p) (lam p.1 p.2) (hη p) (tt p) (htt p)]
    funext m
    by_cases hm : cls n k p.1 m
    · simp [hm, cls_range hm]; ring
    · simp [hm, htt p m hm]
  simp only [hl]
  funext m
  rw [Finset.sum_apply]
  by_cases hm : m.val + k < n
  · obtain ⟨c0, hc0⟩ := cls_exists hm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c0]
    · have := hT c0 m
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [tt, hc0]
    · intro c _ hc
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ cls n k c m := fun h => hc (cls_unique h hc0)
      simp [this]
    · simp
  · have h0 : ∀ c, ¬ cls n k c m := fun c h => hm (cls_range h)
    simp [h0, lay, hm]

theorem zipWith_ofFn' {α β γ : Type*} {m : ℕ} (f : α → β → γ) (a : Fin m → α) (b : Fin m → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem <;> simp

theorem lay_comm {k : ℕ} (hk : 1 ≤ k) {x y : SL n K} (hx : x ∈ Ulay n K k) (hy : y ∈ Ulay n K k) :
    x * y * x⁻¹ * y⁻¹ ∈ Ulay n K (k + 1) := by
  have h1 : x * y * x⁻¹ * y⁻¹ ∈ Ulay n K k :=
    mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  rw [mem_Ulay_succ_iff hk h1]
  rw [lay_mul hk (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy),
    lay_mul hk (mul_mem hx hy) (inv_mem hx), lay_mul hk hx hy, lay_inv hk hx, lay_inv hk hy]
  abel

/-- The `k`-th superdiagonal as a homomorphism on `U_k`. -/
noncomputable def layHom {k : ℕ} (hk : 1 ≤ k) : Ulay n K k →* Multiplicative (Fin n → K) where
  toFun g := Multiplicative.ofAdd (lay k g.1)
  map_one' := by simp [lay_one k hk]
  map_mul' a b := by
    simp only [Subgroup.coe_mul]
    rw [lay_mul hk a.2 b.2]; rfl

theorem Ulay_succ_normal {k : ℕ} (hk : 1 ≤ k) :
    ((Ulay n K (k + 1)).subgroupOf (Ulay n K k)).Normal := by
  have : (Ulay n K (k + 1)).subgroupOf (Ulay n K k) = (layHom (n := n) (K := K) hk).ker := by
    ext ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem_Ulay_succ_iff hk hg]
    simp [layHom]
  rw [this]
  exact MonoidHom.normal_ker _

theorem layer_cover [Finite K] {k : ℕ} (hk : 1 ≤ k) (hK : 2 < Nat.card K)
    (σ : Fin 9 → K ≃+* K) (ε : Fin 9 → ℕ) (hε : ∀ j, ε j ≤ 1) :
    ∃ η : Fin 9 → Fin n → Kˣ, ∀ g ∈ Ulay n K k, ∃ x : Fin 9 → SL n K, (∀ j, x j ∈ Ulay n K k) ∧
      (prodFin fun j => twComm (bet (η j) (σ j) (ε j)) (x j))⁻¹ * g ∈ Ulay n K (k + 1) := by
  classical
  let E : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  obtain ⟨η', e', hcore⟩ := core (n := n) hk hK (fun p => σ (E p)) (fun p => ε (E p))
    (fun p => hε _)
  let η : Fin 9 → Fin n → Kˣ := fun j => η' (E.symm j)
  let e : Fin 9 → ℕ := fun j => e' (E.symm j)
  refine ⟨η, ?_⟩
  -- the covering by the powers
  have hpow : LayerCovers (Ulay n K k) (Ulay n K (k + 1))
      (List.zipWith (fun β e => β ^ e) (List.ofFn fun j => bet (η j) (σ j) (ε j)) (List.ofFn e)) := by
    intro g hg
    obtain ⟨x', hx', hsum⟩ := hcore g hg
    refine ⟨List.ofFn fun j => x' (E.symm j), by simp, ?_, ?_⟩
    · intro y hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      exact hx' _
    · rw [zipWith_ofFn', zipWith_ofFn']
      set γ : Fin 9 → MulAut (SL n K) := fun j => bet (η j) (σ j) (ε j) ^ e j with hγ
      have hγinv : ∀ j, ∀ x ∈ Ulay n K k, γ j x ∈ Ulay n K k := fun j => bet_mem_Ulay _ _ _ _ k
      have hmem : ∀ j, twComm (γ j) (x' (E.symm j)) ∈ Ulay n K k := fun j =>
        mul_mem (inv_mem (hx' _)) (hγinv j _ (hx' _))
      have hP : (List.ofFn fun j => twComm (γ j) (x' (E.symm j))).prod ∈ Ulay n K k :=
        Subgroup.list_prod_mem _ fun y hy => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact hmem j
      have hlayP : lay k (List.ofFn fun j => twComm (γ j) (x' (E.symm j))).prod = lay k g := by
        rw [lay_list_prod hk _ (fun y hy => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact hmem j), List.map_ofFn, List.sum_ofFn,
          ← hsum]
        rw [← Equiv.sum_comp E]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Function.comp_apply, hγ, η, e, Equiv.symm_apply_apply]
      rw [mem_Ulay_succ_iff hk (mul_mem (inv_mem hP) hg), lay_mul hk (inv_mem hP) hg,
        lay_inv hk hP, hlayP]
      simp
  have hbase := LayerCovers.of_pow (Ulay n K k) (Ulay n K (k + 1)) (Ulay_succ_normal hk)
    (fun x hx y hy => lay_comm hk hx hy) (List.ofFn fun j => bet (η j) (σ j) (ε j)) (List.ofFn e)
    (by simp) (fun β hβ x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hβ
      simpa using bet_mem_Ulay (η j) (σ j) (ε j) 1 k x hx)
    (fun β hβ x hx => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hβ
      simpa using bet_mem_Ulay (η j) (σ j) (ε j) 1 (k + 1) x hx) hpow
  intro g hg
  obtain ⟨xs, hlen, hxs, hprod⟩ := hbase g hg
  have hlen' : xs.length = 9 := by simpa using hlen
  refine ⟨fun j => xs.get (Fin.cast hlen'.symm j), fun j => hxs _ (List.get_mem _ _), ?_⟩
  have : xs = List.ofFn fun j => xs.get (Fin.cast hlen'.symm j) := by
    refine List.ext_getElem (by simp [hlen']) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]; rfl
  rw [this, zipWith_ofFn'] at hprod
  exact hprod

end NikolovSegal.Quasisimple.LargeField.A
