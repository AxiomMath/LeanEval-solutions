module

public import CFSG.LieType.Ree.SuzukiOrder
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Ore's conjecture for the Suzuki groups: matrix model

For a finite field `K` with `|K| = 2^(2a+1)`, `a ≥ 1`, every element of the Suzuki group
`suzukiGroup a K` is a commutator. Route: Bruhat decomposition `B ∪ B W B` with Borel
`B = Q ⋊ T`; torus elements `D l` and unipotent `S s₁ s₂` are commutators (`D_mem`, `S_mem`,
`borel_mem`) via the conjugation identity `exists_conj_eq`, and the remaining cells are handled
by an Ellers–Gordeev step (`eg_core`, `eg_step`, `SW_mem`, `bruhat_mem`). Main result:
`commutatorSet_eq_univ`.
-/

public section

namespace CFSG.LeanEval.Ore.SuzukiCore

open CFSG.Blueprint CFSG.LieType.Ree
open scoped commutatorElement

variable {a : ℕ} {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2 ^ (2 * a + 1))

/-- `commutatorSet` is closed under conjugation. -/
theorem conj_mem_commutatorSet {G : Type*} [Group G] {g : G} (c : G) (hg : g ∈ commutatorSet G) :
    c * g * c⁻¹ ∈ commutatorSet G := by
  obtain ⟨x, y, rfl⟩ := mem_commutatorSet_iff.1 hg
  exact mem_commutatorSet_iff.2 ⟨c * x * c⁻¹, c * y * c⁻¹, by simp [commutatorElement_def, mul_assoc]⟩

include hK in
/-- The key matrix identity (constants `0`, `1` only). -/
theorem key_identity :
    suzukiSElt a K 0 1 * suzukiWElt a K * suzukiSElt a K 0 1 =
      suzukiSElt a K 1 1 * (suzukiWElt a K * suzukiSElt a K 1 1 * suzukiWElt a K) := by
  obtain ⟨h2, -⟩ := suzuki_frob_data a hK
  have hW : suzukiW K = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suzukiW]
  have h3 : (1 : K) + 1 + 1 = 1 := by linear_combination h2
  have h11 : (1 : K) + 1 = 0 := by linear_combination h2
  refine suzukiSElt_ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, coe_suzukiSElt, coe_suzukiWElt, hW]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suzukiS, suzukiN, Matrix.mul_apply, Fin.sum_univ_four, h3, h11]


/-! ### Units of `K` -/

include hK in
/-- The unit group of `K` has `2^(2a+1) - 1` elements. -/
theorem card_units_eq : Nat.card Kˣ = 2 ^ (2 * a + 1) - 1 := by
  rw [Nat.card_units, hK]

include hK in
/-- For `l ≠ 1`, `l ^ (2^(a+1)+1) ≠ 1` (the exponent is coprime to `|Kˣ|`). -/
theorem pow_theta_ne_one {l : Kˣ} (hl : l ≠ 1) : (l : K) ^ (2 ^ (a + 1) + 1) ≠ 1 := by
  intro h
  have h1 : l ^ (2 ^ (a + 1) + 1) = 1 := Units.ext (by simpa using h)
  apply hl
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ (2 * a + 1) = r + 1 :=
    ⟨2 ^ (2 * a + 1) - 1, by have := Nat.one_le_two_pow (n := 2 * a + 1); omega⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ (a + 1) = s + 1 :=
    ⟨2 ^ (a + 1) - 1, by have := Nat.one_le_two_pow (n := a + 1); omega⟩
  have ht : (s + 1) * (s + 1) = 2 * (r + 1) := by
    rw [← hs, ← hr]; ring
  have hn : Nat.card Kˣ = r := by rw [card_units_eq hK, hr]; rfl
  have hpow : l ^ r = 1 := hn ▸ pow_card_eq_one'
  have e1 : (2 ^ (a + 1) + 1) * s = 2 * r + 1 := by
    rw [hs]; nlinarith [ht]
  have e2 : l ^ (2 * r + 1) = l := by
    rw [pow_succ, mul_comm 2 r, pow_mul, hpow, one_pow, one_mul]
  rw [← e2, ← e1, pow_mul, h1, one_pow]

include hK in
/-- Every unit of `K` is a square (characteristic two, so squaring is bijective). -/
theorem exists_sq (l : Kˣ) : ∃ μ : Kˣ, μ * μ = l := by
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ (2 * a + 1) = r + 1 :=
    ⟨2 ^ (2 * a + 1) - 1, by have := Nat.one_le_two_pow (n := 2 * a + 1); omega⟩
  have hn : Nat.card Kˣ = r := by rw [card_units_eq hK, hr]; rfl
  have hpow : l ^ r = 1 := hn ▸ pow_card_eq_one'
  refine ⟨l ^ (2 ^ (2 * a)), ?_⟩
  rw [← pow_add]
  have : 2 ^ (2 * a) + 2 ^ (2 * a) = r + 1 := by rw [← hr, pow_succ]; ring
  rw [this, pow_succ, hpow, one_mul]

include hK in
/-- For `a ≥ 1` the field `K` has a unit different from `1`. -/
theorem exists_ne_one (ha : 1 ≤ a) : ∃ l : Kˣ, l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have : Subsingleton Kˣ := ⟨fun x y => by rw [hcon x, hcon y]⟩
  have h1 : Nat.card Kˣ = 1 := Nat.card_of_subsingleton 1
  rw [card_units_eq hK] at h1
  have : 2 ^ 3 ≤ 2 ^ (2 * a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Borel elements -/

include hK in
/-- Commutation rule: `S u v * D l = D l * S (l u) (l^(2^(a+1)+1) v)`. -/
theorem S_mul_D (l : Kˣ) (u v : K) :
    suzukiSElt a K u v * suzukiDElt a K l =
      suzukiDElt a K l * suzukiSElt a K ((l : K) * u) ((l : K) ^ (2 ^ (a + 1) + 1) * v) := by
  rw [← suzukiDElt_conj hK l u v, mul_assoc, ← mul_assoc (suzukiDElt a K l),
    mul_inv_cancel, one_mul]

include hK in
/-- Every element of `D l · S s₁ s₂` is `Q`-conjugate to `D l` when `l ≠ 1`. -/
theorem exists_conj_eq {l : Kˣ} (hl : l ≠ 1) (s₁ s₂ : K) :
    ∃ c d : K, suzukiSElt a K c d * suzukiDElt a K l * (suzukiSElt a K c d)⁻¹ =
      suzukiDElt a K l * suzukiSElt a K s₁ s₂ := by
  obtain ⟨h2, -⟩ := suzuki_frob_data a hK
  have hl1 : (l : K) + 1 ≠ 0 := by
    intro h
    apply hl
    exact Units.ext (by rw [Units.val_one]; linear_combination h - h2)
  have hlam : (l : K) ^ (2 ^ (a + 1) + 1) + 1 ≠ 0 := by
    intro h
    exact pow_theta_ne_one hK hl (by linear_combination h - h2)
  set c : K := s₁ / ((l : K) + 1) with hc
  set e : K := s₂ + c ^ (2 ^ (a + 1) + 1) + ((l : K) * c) ^ 2 ^ (a + 1) * c with he
  set d : K := e / ((l : K) ^ (2 ^ (a + 1) + 1) + 1) with hd
  refine ⟨c, d, ?_⟩
  have hcl : ((l : K) + 1) * c = s₁ := by rw [hc]; field_simp
  have hdl : ((l : K) ^ (2 ^ (a + 1) + 1) + 1) * d = e := by rw [hd]; field_simp
  have h1 : suzukiSElt a K c d * suzukiDElt a K l * (suzukiSElt a K c d)⁻¹ =
      suzukiDElt a K l * ((suzukiDElt a K l)⁻¹ * suzukiSElt a K c d * suzukiDElt a K l) *
        (suzukiSElt a K c d)⁻¹ := by group
  rw [h1, suzukiDElt_conj hK, suzukiSElt_inv hK, mul_assoc, suzukiSElt_mul hK]
  congr 2
  · linear_combination hcl
  · rw [he] at hdl
    have hp : ((l : K) * c) ^ 2 ^ (a + 1) = (l : K) ^ 2 ^ (a + 1) * c ^ 2 ^ (a + 1) := mul_pow _ _ _
    linear_combination hdl + (c ^ (2 ^ (a + 1) + 1) + ((l : K) * c) ^ 2 ^ (a + 1) * c) * h2

include hK in
/-- Every torus element `D l` is a commutator. -/
theorem D_mem (l : Kˣ) : suzukiDElt a K l ∈ commutatorSet (suzukiGroup a K) := by
  obtain ⟨μ, hμ⟩ := exists_sq hK l
  refine mem_commutatorSet_iff.2 ⟨suzukiDElt a K μ, suzukiWElt a K, ?_⟩
  have hW : suzukiWElt a K * suzukiDElt a K μ⁻¹ * suzukiWElt a K = suzukiDElt a K μ := by
    rw [suzukiWElt_D_W hK, inv_inv]
  rw [commutatorElement_def, suzukiDElt_inv, suzukiWElt_inv, mul_assoc, mul_assoc, ← mul_assoc
    (suzukiWElt a K), hW, suzukiDElt_mul, hμ]

include hK in
/-- Every unipotent element `S s₁ s₂` is a commutator. -/
theorem S_mem (ha : 1 ≤ a) (s₁ s₂ : K) :
    suzukiSElt a K s₁ s₂ ∈ commutatorSet (suzukiGroup a K) := by
  obtain ⟨l, hl⟩ := exists_ne_one hK ha
  obtain ⟨c, d, h⟩ := exists_conj_eq hK hl s₁ s₂
  refine mem_commutatorSet_iff.2 ⟨(suzukiDElt a K l)⁻¹, suzukiSElt a K c d, ?_⟩
  rw [commutatorElement_def, inv_inv]
  calc _ = (suzukiDElt a K l)⁻¹ * (suzukiSElt a K c d * suzukiDElt a K l * (suzukiSElt a K c d)⁻¹) := by
        group
    _ = _ := by rw [h]; group

include hK in
/-- Every element `S u v * D l` of the Borel subgroup is a commutator. -/
theorem borel_mem (ha : 1 ≤ a) (u v : K) (l : Kˣ) :
    suzukiSElt a K u v * suzukiDElt a K l ∈ commutatorSet (suzukiGroup a K) := by
  by_cases hl : l = 1
  · subst hl
    rw [suzukiDElt_one, mul_one]
    exact S_mem hK ha u v
  · obtain ⟨c, d, h⟩ := exists_conj_eq hK hl ((l : K) * u) ((l : K) ^ (2 ^ (a + 1) + 1) * v)
    rw [S_mul_D hK, ← h]
    exact conj_mem_commutatorSet _ (D_mem hK l)

/-- Group-theoretic core of the Ellers–Gordeev step. -/
theorem eg_core {G : Type*} [Group G] {x z h A B : G} (h1 : x * h = A * h * A⁻¹)
    (h2 : h⁻¹ * z = B * h⁻¹ * B⁻¹) : x * z ∈ commutatorSet G := by
  have : x * z = A * ⁅h, A⁻¹ * B⁆ * A⁻¹ := by
    calc x * z = (x * h) * (h⁻¹ * z) := by group
      _ = _ := by rw [h1, h2, commutatorElement_def]; group
  rw [this]
  exact conj_mem_commutatorSet _ (mem_commutatorSet_iff.2 ⟨_, _, rfl⟩)

/-- If `W² = 1`, conjugation by `W` is multiplicative: `W (p q) W = (W p W)(W q W)`. -/
theorem W_mul {G : Type*} [Group G] {W : G} (hW : W * W = 1) (p q : G) :
    W * (p * q) * W = (W * p * W) * (W * q * W) := by
  calc W * (p * q) * W = W * p * 1 * q * W := by simp [mul_assoc]
    _ = W * p * (W * W) * q * W := by rw [hW]
    _ = _ := by simp [mul_assoc]

/-- If `W² = 1`, conjugation by `W` commutes with inversion. -/
theorem W_inv {G : Type*} [Group G] {W : G} (hW : W * W = 1) (p : G) :
    W * p⁻¹ * W = (W * p * W)⁻¹ := by
  have : W⁻¹ = W := inv_eq_of_mul_eq_one_right hW
  rw [mul_inv_rev, mul_inv_rev, this, mul_assoc]

include hK in
/-- Products `S p q * (W S r s W)` of a unipotent with a `W`-conjugate unipotent are commutators. -/
theorem eg_step (ha : 1 ≤ a) (p q r s : K) :
    suzukiSElt a K p q * (suzukiWElt a K * suzukiSElt a K r s * suzukiWElt a K) ∈
      commutatorSet (suzukiGroup a K) := by
  obtain ⟨l, hl⟩ := exists_ne_one hK ha
  obtain ⟨c, d, hA⟩ := exists_conj_eq hK hl ((l : K) * p) ((l : K) ^ (2 ^ (a + 1) + 1) * q)
  obtain ⟨c', d', hB⟩ := exists_conj_eq hK hl r s
  have hWW := suzukiWElt_mul_self (a := a) (K := K)
  have hWD : suzukiWElt a K * suzukiDElt a K l * suzukiWElt a K = (suzukiDElt a K l)⁻¹ := by
    rw [suzukiWElt_D_W hK l, suzukiDElt_inv]
  refine eg_core (h := suzukiDElt a K l) (A := suzukiSElt a K c d)
    (B := suzukiWElt a K * suzukiSElt a K c' d' * suzukiWElt a K) ?_ ?_
  · rw [hA, S_mul_D hK]
  · have e1 : suzukiWElt a K * (suzukiDElt a K l * suzukiSElt a K r s) * suzukiWElt a K =
        (suzukiDElt a K l)⁻¹ * (suzukiWElt a K * suzukiSElt a K r s * suzukiWElt a K) := by
      rw [W_mul hWW, hWD]
    rw [← e1, ← hB, W_mul hWW, W_mul hWW, hWD, ← W_inv hWW]

include hK in
/-- Elements `S u v * W` are commutators. -/
theorem SW_mem (ha : 1 ≤ a) (u v : K) :
    suzukiSElt a K u v * suzukiWElt a K ∈ commutatorSet (suzukiGroup a K) := by
  set c := suzukiSElt a K 0 1 with hc
  have hcc : c * c = 1 := by
    rw [hc, suzukiSElt_mul hK, ← suzukiSElt_zero_zero hK]
    obtain ⟨h2, -⟩ := suzuki_frob_data a hK
    congr 1
    · simp
    · simp [zero_pow (pow_ne_zero (a + 1) two_ne_zero)]
      linear_combination h2
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  obtain ⟨p, q, hpq⟩ : ∃ p q, c * suzukiSElt a K u v * c = suzukiSElt a K p q := by
    rw [hc, suzukiSElt_mul hK, suzukiSElt_mul hK]
    exact ⟨_, _, rfl⟩
  obtain ⟨p', q', hpq'⟩ : ∃ p' q', suzukiSElt a K p q * suzukiSElt a K 1 1 =
      suzukiSElt a K p' q' := ⟨_, _, suzukiSElt_mul hK _ _ _ _⟩
  have hk : c * suzukiWElt a K * c = suzukiSElt a K 1 1 *
      (suzukiWElt a K * suzukiSElt a K 1 1 * suzukiWElt a K) := key_identity hK
  have hconj : c * (suzukiSElt a K u v * suzukiWElt a K) * c⁻¹ =
      suzukiSElt a K p' q' * (suzukiWElt a K * suzukiSElt a K 1 1 * suzukiWElt a K) := by
    rw [← hpq', hci, mul_assoc (suzukiSElt a K p q), ← hk, ← hpq]
    calc c * (suzukiSElt a K u v * suzukiWElt a K) * c
        = c * suzukiSElt a K u v * (c * c) * suzukiWElt a K * c := by
          rw [hcc]; simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
  have h4 : c * (suzukiSElt a K u v * suzukiWElt a K) * c⁻¹ ∈ commutatorSet (suzukiGroup a K) := by
    rw [hconj]; exact eg_step hK ha p' q' 1 1
  have h5 := conj_mem_commutatorSet c⁻¹ h4
  rwa [show c⁻¹ * (c * (suzukiSElt a K u v * suzukiWElt a K) * c⁻¹) * c⁻¹⁻¹ =
    suzukiSElt a K u v * suzukiWElt a K by group] at h5

include hK in
/-- Elements of the big Bruhat cell `S u v * D l * W * S c d` are commutators. -/
theorem bruhat_mem (ha : 1 ≤ a) (u v : K) (l : Kˣ) (c d : K) :
    suzukiSElt a K u v * suzukiDElt a K l * suzukiWElt a K * suzukiSElt a K c d ∈
      commutatorSet (suzukiGroup a K) := by
  obtain ⟨p, q, hpq⟩ : ∃ p q, suzukiSElt a K c d * suzukiSElt a K u v = suzukiSElt a K p q :=
    ⟨_, _, suzukiSElt_mul hK _ _ _ _⟩
  obtain ⟨μ, hμ⟩ := exists_sq hK l⁻¹
  have hWW := suzukiWElt_mul_self (a := a) (K := K)
  have hWD : suzukiWElt a K * (suzukiDElt a K μ)⁻¹ = suzukiDElt a K μ * suzukiWElt a K := by
    have h := suzukiWElt_D_W hK μ⁻¹
    rw [inv_inv] at h
    rw [suzukiDElt_inv]
    calc suzukiWElt a K * suzukiDElt a K μ⁻¹
        = (suzukiWElt a K * suzukiDElt a K μ⁻¹ * suzukiWElt a K) * suzukiWElt a K := by
          rw [mul_assoc _ _ (suzukiWElt a K), mul_assoc, hWW, mul_one]
      _ = _ := by rw [h]
  have hl1 : suzukiDElt a K μ * suzukiDElt a K l * suzukiDElt a K μ = 1 := by
    rw [suzukiDElt_mul, suzukiDElt_mul, ← suzukiDElt_one (a := a) (K := K)]
    congr 1
    rw [mul_right_comm, hμ, inv_mul_cancel]
  have e1 : suzukiSElt a K c d * (suzukiSElt a K u v * suzukiDElt a K l * suzukiWElt a K *
      suzukiSElt a K c d) * (suzukiSElt a K c d)⁻¹ =
      suzukiSElt a K p q * suzukiDElt a K l * suzukiWElt a K := by
    rw [← hpq]; group
  have e2 : suzukiDElt a K μ * (suzukiSElt a K p q * suzukiDElt a K l * suzukiWElt a K) *
      (suzukiDElt a K μ)⁻¹ =
      (suzukiDElt a K μ * suzukiSElt a K p q * (suzukiDElt a K μ)⁻¹) * suzukiWElt a K := by
    have e2a : suzukiDElt a K μ * (suzukiSElt a K p q * suzukiDElt a K l * suzukiWElt a K) *
        (suzukiDElt a K μ)⁻¹ = (suzukiDElt a K μ * suzukiSElt a K p q * (suzukiDElt a K μ)⁻¹) *
          (suzukiDElt a K μ * suzukiDElt a K l * (suzukiWElt a K * (suzukiDElt a K μ)⁻¹)) := by
      group
    have e2b : suzukiDElt a K μ * suzukiDElt a K l * (suzukiDElt a K μ * suzukiWElt a K) =
        suzukiWElt a K := by rw [← mul_assoc, hl1, one_mul]
    rw [e2a, hWD, e2b]
  obtain ⟨p', q', hS⟩ : ∃ p' q', suzukiDElt a K μ * suzukiSElt a K p q * (suzukiDElt a K μ)⁻¹ =
      suzukiSElt a K p' q' := ⟨_, _, suzukiDElt_conj' hK μ p q⟩
  have h := SW_mem hK ha p' q'
  have f0 : suzukiSElt a K p' q' * suzukiWElt a K = suzukiDElt a K μ *
      (suzukiSElt a K p q * suzukiDElt a K l * suzukiWElt a K) * (suzukiDElt a K μ)⁻¹ := by
    rw [e2, hS]
  have h1 := conj_mem_commutatorSet (suzukiDElt a K μ)⁻¹ h
  rw [f0, show (suzukiDElt a K μ)⁻¹ * (suzukiDElt a K μ *
    (suzukiSElt a K p q * suzukiDElt a K l * suzukiWElt a K) * (suzukiDElt a K μ)⁻¹) *
    (suzukiDElt a K μ)⁻¹⁻¹ = suzukiSElt a K p q * suzukiDElt a K l * suzukiWElt a K by group] at h1
  have h2 := conj_mem_commutatorSet (suzukiSElt a K c d)⁻¹ h1
  rw [← e1] at h2
  rwa [show (suzukiSElt a K c d)⁻¹ * (suzukiSElt a K c d * (suzukiSElt a K u v *
    suzukiDElt a K l * suzukiWElt a K * suzukiSElt a K c d) * (suzukiSElt a K c d)⁻¹) *
    (suzukiSElt a K c d)⁻¹⁻¹ = suzukiSElt a K u v * suzukiDElt a K l * suzukiWElt a K *
      suzukiSElt a K c d by group] at h2

include hK in
/-- Every element of `suzukiGroup a K` is a commutator. -/
theorem mem_commutatorSet_all (ha : 1 ≤ a) (g : suzukiGroup a K) :
    g ∈ commutatorSet (suzukiGroup a K) := by
  rcases (suzuki_bruhat_normal_form hK g).1 with ⟨u, v, l, rfl⟩ | ⟨u, v, l, c, d, rfl⟩
  · exact borel_mem hK ha u v l
  · exact bruhat_mem hK ha u v l c d

include hK in
/-- Ore's conjecture for the Suzuki group `suzukiGroup a K` with `|K| = 2^(2a+1)`, `a ≥ 1`. -/
theorem commutatorSet_eq_univ (ha : 1 ≤ a) : commutatorSet (suzukiGroup a K) = Set.univ :=
  Set.eq_univ_of_forall (mem_commutatorSet_all hK ha)

end CFSG.LeanEval.Ore.SuzukiCore
