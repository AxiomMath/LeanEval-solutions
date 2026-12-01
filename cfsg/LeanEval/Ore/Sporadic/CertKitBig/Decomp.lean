module

public import LeanEval.Ore.Sporadic.CertKitBig.Defs

/-!
# CertKitBig: `orb`, `base`, `card` from `|Gp| ≤ ∏ cnt_i` (generic, any transversal family)

A family `τ i k ∈ Gp` (`i < m`, `k < cnt i`) of elements fixing the base points `< i` whose images of
the point `i` are pairwise distinct, together with `|Gp| ≤ ∏ cnt i`, is a complete family of coset
representatives for the stabiliser chain: the product map is a bijection.  This yields the chain
facts needed by `Setup` (`cover`, `base`) and `|Gp| = ∏ cnt i`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ}

/-- Transversal family conditions (to be kernel-checked pointwise for the concrete family). -/
structure TransvData (Gp : Subgroup (P n)) (m : ℕ) (cnt : ℕ → ℕ) (τ : ℕ → ℕ → P n) : Prop where
  mem : ∀ i < m, ∀ k < cnt i, τ i k ∈ Gp
  fix : ∀ i < m, ∀ k < cnt i, ∀ j < i, app (τ i k) j = j
  inj : ∀ i < m, ∀ k < cnt i, ∀ k' < cnt i, app (τ i k) i = app (τ i k') i → k = k'

/-- `∏_{l ∈ [i, i+d)} cnt l`. -/
@[expose] def prodC (cnt : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => cnt i * prodC cnt (i + 1) d

open Classical in
/-- Elements of `Gp` fixing the base points `< i`. -/
noncomputable def Hset (Gp : Subgroup (P n)) (i : ℕ) : Finset (P n) :=
  Finset.univ.filter fun x => x ∈ Gp ∧ ∀ j < i, app x j = j

/-- Membership in the pointwise-stabiliser chain: `x ∈ Hset Gp i` iff `x ∈ Gp` and `x` fixes the points `< i`. -/
theorem mem_Hset {Gp : Subgroup (P n)} {i : ℕ} {x : P n} :
    x ∈ Hset Gp i ↔ x ∈ Gp ∧ ∀ j < i, app x j = j := by
  unfold Hset; simp

attribute [irreducible] Hset

section

variable {Gp : Subgroup (P n)} {cnt : ℕ → ℕ} {τ : ℕ → ℕ → P n}
  (T : TransvData Gp m cnt τ) (hmn : m ≤ n)
include T hmn

/-- The map `(k, h) ↦ τ_{i,k} h` is injective on `range (cnt i) × H_{i+1}` and lands in `H_i`. -/
theorem Hset_map (i : ℕ) (hi : i < m) :
    Set.MapsTo (fun p : ℕ × P n => τ i p.1 * p.2) ↑((Finset.range (cnt i)) ×ˢ Hset Gp (i + 1))
      ↑(Hset Gp i) ∧
    Set.InjOn (fun p : ℕ × P n => τ i p.1 * p.2) ↑((Finset.range (cnt i)) ×ˢ Hset Gp (i + 1)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp
    obtain ⟨he, hh⟩ := hp
    rw [mem_Hset] at hh
    simp only [Finset.mem_coe]
    rw [mem_Hset]
    refine ⟨Gp.mul_mem (T.mem i hi _ he) hh.1, fun j hj => ?_⟩
    rw [app_mul, hh.2 j (by omega)]
    exact T.fix i hi _ he j hj
  · intro p hp q hq hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    obtain ⟨he, hh⟩ := hp
    obtain ⟨he', hh'⟩ := hq
    rw [mem_Hset] at hh hh'
    have hpt := congrArg (fun y => app y i) hpq
    simp only [app_mul, hh.2 i (by omega), hh'.2 i (by omega)] at hpt
    have hidx : p.1 = q.1 := T.inj i hi _ he _ he' hpt
    exact Prod.ext hidx (by
      simp only at hpq
      rw [hidx] at hpq
      exact mul_left_cancel hpq)

/-- Orbit-stabiliser step: `cnt i · |H_{i+1}| ≤ |H_i|`. -/
theorem Hset_step (i : ℕ) (hi : i < m) :
    cnt i * (Hset Gp (i + 1)).card ≤ (Hset Gp i).card := by
  classical
  have hcard : ((Finset.range (cnt i)) ×ˢ Hset Gp (i + 1)).card = cnt i * (Hset Gp (i + 1)).card := by
    rw [Finset.card_product, Finset.card_range]
  rw [← hcard]
  obtain ⟨h1, h2⟩ := Hset_map T hmn i hi
  exact Finset.card_le_card_of_injOn _ h1 h2

omit T hmn in
/-- The identity lies in every `Hset`. -/
theorem Hset_one (i : ℕ) : (1 : P n) ∈ Hset Gp i := by
  rw [mem_Hset]; exact ⟨Gp.one_mem, fun j _ => app_one j⟩

omit T hmn in
/-- `Hset Gp 0` has the cardinality of `Gp`. -/
theorem Hset_zero_card : (Hset Gp 0).card = Nat.card Gp := by
  classical
  have : Hset Gp 0 = (Gp : Set (P n)).toFinset := by
    ext x; rw [mem_Hset]; simp
  rw [this, Set.toFinset_card, Nat.card_eq_fintype_card]
  rfl

/-- Lower bound on `|H_i|` by the product of the orbit counts from level `i` on. -/
theorem prodC_low : ∀ d i, i + d = m → prodC cnt i d ≤ (Hset Gp i).card := by
  intro d
  induction d with
  | zero =>
    intro i _
    simp only [prodC]
    exact Finset.card_pos.2 ⟨1, Hset_one i⟩
  | succ d ih =>
    intro i hi
    have h1 := Hset_step T hmn i (by omega)
    have h2 := ih (i + 1) (by omega)
    calc prodC cnt i (d + 1) = cnt i * prodC cnt (i + 1) d := rfl
      _ ≤ cnt i * (Hset Gp (i + 1)).card := Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1

/-- Upper bound on `|H_i|` by the product of the orbit counts, given `|Gp| ≤ ∏ cnt`. -/
theorem prodC_up (hle : Nat.card Gp ≤ prodC cnt 0 m) :
    ∀ i, i ≤ m → (Hset Gp i).card ≤ prodC cnt i (m - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Hset_zero_card, Nat.sub_zero]; exact hle
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have h1 := Hset_step T hmn i (by omega)
    have hm : m - i = (m - (i + 1)) + 1 := by omega
    rw [hm] at h0
    have h0' : (Hset Gp i).card ≤ cnt i * prodC cnt (i + 1) (m - (i + 1)) := h0
    have hpos : 0 < (Hset Gp i).card := Finset.card_pos.2 ⟨1, Hset_one i⟩
    have hlen : 0 < cnt i := by
      rcases Nat.eq_zero_or_pos (cnt i) with h | h
      · rw [h, zero_mul] at h0'; omega
      · exact h
    exact Nat.le_of_mul_le_mul_left (le_trans h1 h0') hlen

/-- If `|Gp| ≤ ∏ cnt`, then `|H_i|` equals the product of the orbit counts from level `i` on. -/
theorem Hset_eq (hle : Nat.card Gp ≤ prodC cnt 0 m) (i : ℕ) (hi : i ≤ m) :
    (Hset Gp i).card = prodC cnt i (m - i) :=
  le_antisymm (prodC_up T hmn hle i hi) (prodC_low T hmn _ i (by omega))

/-- Surjectivity of the factorisation map onto `H_i` (every element is `τ_{i,k} h`), given `|Gp| ≤ ∏ cnt`. -/
theorem Hset_surj (hle : Nat.card Gp ≤ prodC cnt 0 m) (i : ℕ) (hi : i < m) :
    ∀ x ∈ Hset Gp i, ∃ p ∈ (Finset.range (cnt i)) ×ˢ Hset Gp (i + 1), x = τ i p.1 * p.2 := by
  classical
  obtain ⟨h1, h2⟩ := Hset_map T hmn i hi
  have e1 := Hset_eq T hmn hle i hi.le
  have e2 := Hset_eq T hmn hle (i + 1) hi
  have hm : m - i = (m - (i + 1)) + 1 := by omega
  rw [hm] at e1
  have hcard : ((Finset.range (cnt i)) ×ˢ Hset Gp (i + 1)).card = (Hset Gp i).card := by
    rw [Finset.card_product, Finset.card_range, e1, e2]; rfl
  have := Finset.surj_on_of_inj_on_of_card_le (s := (Finset.range (cnt i)) ×ˢ Hset Gp (i + 1))
    (t := Hset Gp i) (fun p _ => τ i p.1 * p.2) (fun p hp => h1 (Finset.mem_coe.2 hp))
    (fun a b ha hb h => h2 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h) (by rw [hcard])
  intro x hx
  obtain ⟨p, hp, hxp⟩ := this x hx
  exact ⟨p, hp, hxp⟩

/-- **cover**: every element of `Gp` fixing the base points `< i` moves `i` like some `τ i k`. -/
theorem cover_of_decomp (hle : Nat.card Gp ≤ prodC cnt 0 m) :
    ∀ i < m, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ k < cnt i, (∀ j < i, app (τ i k) j = j) ∧ app (τ i k) i = app x i := by
  intro i hi x hx hfix
  obtain ⟨p, hp, hxp⟩ := Hset_surj T hmn hle i hi x (by rw [mem_Hset]; exact ⟨hx, hfix⟩)
  simp only [Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨he, hh⟩ := hp
  rw [mem_Hset] at hh
  refine ⟨p.1, he, T.fix i hi _ he, ?_⟩
  rw [hxp, app_mul, hh.2 i (by omega)]

/-- **base**: an element of `Gp` fixing all base points is trivial. -/
theorem base_of_decomp (hle : Nat.card Gp ≤ prodC cnt 0 m) :
    ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1 := by
  intro x hx hfix
  have hc := Hset_eq T hmn hle m le_rfl
  have h1 : (Hset Gp m).card ≤ 1 := by rw [hc]; simp [prodC]
  have hx' : x ∈ Hset Gp m := by rw [mem_Hset]; exact ⟨hx, hfix⟩
  exact Finset.card_le_one.1 h1 x hx' 1 (Hset_one m)

/-- the order -/
theorem card_of_decomp (hle : Nat.card Gp ≤ prodC cnt 0 m) : Nat.card Gp = prodC cnt 0 m := by
  have hc := Hset_eq T hmn hle 0 (Nat.zero_le _)
  rw [Hset_zero_card, Nat.sub_zero] at hc
  exact hc

end

end CFSG.LeanEval.Ore.CertKitBig
