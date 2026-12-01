module

public import LeanEval.Ore.Lie.GLCore.Split3Defs
public import LeanEval.Ore.Lie.GLCore.Split3Count
public import Mathlib.Algebra.CharP.CharAndCard

/-!
# Helper lemmas for the W-stage of `split_three`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem finrank_comap_le' [FiniteDimensional K V] (f : V →ₗ[K] V) (U : Submodule K V) :
    finrank K (U.comap f) ≤ finrank K U + finrank K (LinearMap.ker f) := by
  have h := LinearMap.lift_rank_comap_le (f := f) U
  simp only [Cardinal.lift_id] at h
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

theorem card_le_pow [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V] (S : Submodule K V)
    {d : ℕ} (h : finrank K S ≤ d) : Nat.card S ≤ 3 ^ d := by
  rw [Module.natCard_eq_pow_finrank (K := K), hK]
  exact Nat.pow_le_pow_right (by norm_num) h

theorem card_eq_pow [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V] (S : Submodule K V) :
    Nat.card S = 3 ^ finrank K S := by
  rw [Module.natCard_eq_pow_finrank (K := K), hK]

theorem charP_three [Finite K] (hK : Nat.card K = 3) : CharP K 3 := by
  haveI := Fintype.ofFinite K
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hK)

theorem field3_cases [Finite K] (hK : Nat.card K = 3) (c : K) : c = 0 ∨ c = 1 ∨ c = -1 := by
  haveI := charP_three hK
  classical
  haveI := Fintype.ofFinite K
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K 3] at this
    omega
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have h1m : (1 : K) ≠ -1 := by
    intro h
    apply h2
    calc (2 : K) = 1 + 1 := by norm_num
      _ = 1 + -1 := by rw [← h]
      _ = 0 := by simp
  have hm0 : (-1 : K) ≠ 0 := by simp
  by_contra hcon
  push Not at hcon
  obtain ⟨hc0, hc1, hcm⟩ := hcon
  have hcard : ({0, 1, -1, c} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [Ne.symm hcm]
    · simp [h1m, Ne.symm hc1]  -- placeholder
    · simp [h10.symm, hm0.symm, Ne.symm hc0]
  have := Finset.card_le_univ ({0, 1, -1, c} : Finset K)
  rw [hcard, Fintype.card_eq_nat_card, hK] at this
  omega


theorem shf_apply (A : V →ₗ[K] V) (ε : K) (v : V) : shf A ε v = A v - ε • v := by
  simp [shf]

theorem wsp_pair (x1 x2 : V) : Wsp (K := K) ![x1, x2] = Submodule.span K {x1, x2} := by
  unfold Wsp
  congr 1
  ext v
  simp [Set.mem_range, Fin.exists_fin_two]
  tauto

theorem mem_wsp_pair {x1 x2 w : V} : w ∈ Wsp (K := K) ![x1, x2] ↔ ∃ a b : K, w = a • x1 + b • x2 := by
  rw [wsp_pair, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩

theorem tsp_pair (A : V →ₗ[K] V) (x1 x2 : V) :
    Tsp A ![x1, x2] = Submodule.span K {shf A 1 x1, shf A 1 x2} := by
  unfold Tsp
  rw [wsp_pair, Submodule.map_span]
  congr 1
  ext v; simp [Set.image_insert_eq]

section F1

variable [Finite K] (hK : Nat.card K = 3)

include hK in
theorem three_eq_zero : (3 : K) = 0 := by
  haveI := charP_three hK
  exact_mod_cast CharP.cast_eq_zero K 3

include hK in
theorem three_smul_zero (v : V) : v + v + v = 0 := by
  have h3 := three_eq_zero hK
  have : (3 : K) • v = 0 := by rw [h3, zero_smul]
  rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul] at this
  exact this

include hK in
theorem neg_sub_self (v : V) : -v - v = v := by
  have := three_smul_zero hK v
  have h : -v - v - v = -(v + v + v) := by abel
  rw [this, neg_zero] at h
  exact sub_eq_zero.1 h

include hK in
theorem ker_one_le_range_neg (A : V →ₗ[K] V) :
    LinearMap.ker (shf A 1) ≤ LinearMap.range (shf A (-1)) := by
  intro v hv
  have hAv : A v = v := by
    have := (LinearMap.mem_ker.1 hv); rw [shf_apply] at this; simpa [sub_eq_zero] using this
  refine ⟨-v, ?_⟩
  rw [shf_apply, map_neg, hAv, neg_smul, one_smul, neg_neg]
  exact neg_sub_self hK v

include hK in
theorem ker_neg_le_range_one (A : V →ₗ[K] V) :
    LinearMap.ker (shf A (-1)) ≤ LinearMap.range (shf A 1) := by
  intro v hv
  have hAv : A v = -v := by
    have := (LinearMap.mem_ker.1 hv); rw [shf_apply] at this
    simpa [sub_eq_zero, eq_neg_iff_add_eq_zero] using this
  refine ⟨v, ?_⟩
  rw [shf_apply, hAv, one_smul]
  exact neg_sub_self hK v

end F1


theorem exists_avoid_list [Finite V] (l : List (Submodule K V × V))
    (h : (l.map (fun p => Nat.card p.1)).sum < Nat.card V) : ∃ x : V, ∀ p ∈ l, x - p.2 ∉ p.1 := by
  obtain ⟨x, hx⟩ := exists_avoid_cosets (K := K) (V := V) (ι := Fin l.length)
    (fun i => (l.get i).1) (fun i => (l.get i).2) (by
      have : ∑ i : Fin l.length, Nat.card (l.get i).1 = (l.map (fun p => Nat.card p.1)).sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rwa [this])
  refine ⟨x, fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
  exact hx i


theorem finrank_span_single_le_w (x : V) : finrank K (Submodule.span K {x}) ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, Submodule.span_singleton_eq_bot.2 rfl]; simp
  · exact (finrank_span_singleton hx).le

theorem s3_finrank_span_pair_le [FiniteDimensional K V] (u v : V) :
    finrank K (Submodule.span K {u, v}) ≤ 2 := by
  have h := finrank_range_le_card (R := K) (![u, v] : Fin 2 → V)
  have e : Set.range (![u, v] : Fin 2 → V) = {u, v} := by
    ext w; simp [Fin.exists_fin_two, eq_comm]; tauto
  rw [e] at h
  simpa [Set.finrank] using h

/-- if `x1 ∉ R` and `x2 ∉ R ⊔ ⟨x1⟩` then `W ∩ R = 0` in coordinates -/
theorem wr_zero (R : Submodule K V) (x1 x2 : V) (h1 : x1 ∉ R)
    (h2 : x2 ∉ (R ⊔ Submodule.span K {x1} : Submodule K V)) :
    ∀ a b : K, a • x1 + b • x2 ∈ R → a = 0 ∧ b = 0 := by
  intro a b hab
  have hb : b = 0 := by
    by_contra hb
    apply h2
    have h1' : b • x2 = (a • x1 + b • x2) - a • x1 := by abel
    have h2' : x2 = b⁻¹ • ((a • x1 + b • x2) - a • x1) := by
      rw [← h1', smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [h2']
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hab) ?_)
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  subst hb
  refine ⟨?_, rfl⟩
  by_contra ha
  apply h1
  simp only [zero_smul, add_zero] at hab
  have := Submodule.smul_mem _ a⁻¹ hab
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

theorem comap_span_le_ker (f : V →ₗ[K] V) (x : V) (hx : x ∉ LinearMap.range f) :
    (Submodule.span K {x}).comap f ≤ LinearMap.ker f := by
  intro y hy
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_comap.1 hy)
  by_cases hk0 : k = 0
  · subst hk0; simpa using hk.symm
  · exfalso; apply hx
    have : x = k⁻¹ • f y := by rw [← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

theorem exists_E1 [FiniteDimensional K V] (R : Submodule K V) :
    ∃ E : Submodule K V, finrank K E ≤ 3 ∧ (finrank K R ≤ 3 → E = R) := by
  by_cases h : finrank K R ≤ 3
  · exact ⟨R, h, fun _ => rfl⟩
  · exact ⟨⊥, by simp, fun h' => absurd h' h⟩

theorem exists_E2 [FiniteDimensional K V] (R : Submodule K V) (x : V) :
    ∃ E : Submodule K V, finrank K E ≤ 4 ∧
      (finrank K R ≤ 3 → E = (R ⊔ Submodule.span K {x} : Submodule K V)) ∧
      (finrank K R = 4 → E = R) := by
  by_cases h : finrank K R ≤ 3
  · refine ⟨(R ⊔ Submodule.span K {x} : Submodule K V), ?_, fun _ => rfl, fun h' => by omega⟩
    have := Submodule.finrank_add_le_finrank_add_finrank R (Submodule.span K {x})
    have h1 : finrank K (Submodule.span K {x}) ≤ 1 := finrank_span_single_le_w x
    omega
  · by_cases h4 : finrank K R = 4
    · exact ⟨R, h4.le, fun h' => absurd h' h, fun _ => rfl⟩
    · exact ⟨⊥, by simp, fun h' => absurd h' h, fun h' => absurd h' h4⟩


theorem wsp_inf_bot (R : Submodule K V) (x1 x2 : V)
    (h : ∀ a b : K, a • x1 + b • x2 ∈ R → a = 0 ∧ b = 0) :
    Wsp (K := K) ![x1, x2] ⊓ R = ⊥ := by
  rw [eq_bot_iff]
  intro w ⟨hw, hwR⟩
  obtain ⟨a, b, rfl⟩ := mem_wsp_pair.1 hw
  have := h a b hwR
  rw [this.1, this.2]; simp

end CFSG.LeanEval.Ore.GLCore
