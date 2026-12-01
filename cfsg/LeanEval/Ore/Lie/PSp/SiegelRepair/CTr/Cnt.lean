module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.OptK
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# `n ≥ 4`, `q = 2`: an isotropic `y` with `u ∦ y` and `v ∦ C y`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

lemma notMn_iff {a b : Fin n → K} : ¬ Mn a b ↔ ∀ i j, a i * b j = a j * b i := by
  simp only [Mn, not_exists, not_not]
  constructor
  · intro h i j; linear_combination h i j
  · intro h i j; linear_combination h i j

lemma notMn_add {a b b' : Fin n → K} (h : ¬ Mn a b) (h' : ¬ Mn a b') : ¬ Mn a (b + b') := by
  rw [notMn_iff] at *
  intro i j
  simp only [Pi.add_apply]
  linear_combination h i j + h' i j

lemma notMn_iff_smul {a b : Fin n → K} (ha : a ≠ 0) : ¬ Mn a b ↔ ∃ c : K, b = c • a := by
  rw [notMn_iff]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 ha
  simp only [Pi.zero_apply] at hi0
  constructor
  · intro h
    refine ⟨b i0 / a i0, ?_⟩
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have := h i0 j
    field_simp
    linear_combination this
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma K2_cases [Finite K] (hq : Nat.card K = 2) (x : K) : x = 0 ∨ x = 1 := by
  classical
  haveI := Fintype.ofFinite K
  have hcard : ({0, 1} : Finset K).card = 2 := by
    rw [Finset.card_eq_two]; exact ⟨0, 1, zero_ne_one, rfl⟩
  have : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_eq_nat_card, hq])
  have hx : x ∈ ({0, 1} : Finset K) := by rw [this]; exact Finset.mem_univ x
  simpa using hx

lemma K2_two [Finite K] (hq : Nat.card K = 2) : (2 : K) = 0 := by
  have := card_nsmul_eq_zero' (G := K) (x := 1)
  rw [hq] at this
  simpa using this

lemma cnt_dot_symm (C : Matrix (Fin n) (Fin n) K) (hC : Cᵀ = C) (x y : Fin n → K) :
    x ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ (C *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hC, Matrix.vecMul_transpose, hC, dotProduct_comm]

theorem exists_iso_y_q2 [Finite K] (hq : Nat.card K = 2) (hn : 4 ≤ n)
    {C : Matrix (Fin n) (Fin n) K} (hCs : Cᵀ = C) {u v : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hker : ∀ w, C *ᵥ w = 0 → ¬ Mn u w) :
    ∃ y, y ⬝ᵥ (C *ᵥ y) = 0 ∧ Mn u y ∧ Mn v (C *ᵥ y) := by
  classical
  have h2 := K2_two hq
  have hsq : ∀ c : K, c * c = c := fun c => by rcases K2_cases hq c with rfl | rfl <;> simp
  let Φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun y => y ⬝ᵥ (C *ᵥ y)
      map_add' := fun a b => by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [cnt_dot_symm C hCs b a]
        linear_combination (a ⬝ᵥ (C *ᵥ b)) * h2
      map_smul' := fun c y => by
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          RingHom.id_apply]
        linear_combination (y ⬝ᵥ (C *ᵥ y)) * hsq c }
  have hΦ : ∀ y, Φ y = y ⬝ᵥ (C *ᵥ y) := fun y => rfl
  by_contra hno
  push_neg at hno
  have hadd2 : ∀ a b : Fin n → K, (a + b) + a = b := fun a b => by
    ext i; simp only [Pi.add_apply]; linear_combination (a i) * h2
  -- either `Φ = 0 → ¬ Mn u` or `Φ = 0 → ¬ Mn v (C ·)`
  have claim : (∀ y, Φ y = 0 → ¬ Mn u y) ∨ (∀ y, Φ y = 0 → ¬ Mn v (C *ᵥ y)) := by
    by_contra hc
    push_neg at hc
    obtain ⟨⟨a, ha0, hua⟩, ⟨b, hb0, hvb⟩⟩ := hc
    have hva : ¬ Mn v (C *ᵥ a) := hno a (by rw [← hΦ]; exact ha0) hua
    have hub : ¬ Mn u b := fun hub => hno b (by rw [← hΦ]; exact hb0) hub hvb
    have hab : Φ (a + b) = 0 := by rw [map_add, ha0, hb0, add_zero]
    have hadd2' : ∀ a b : Fin n → K, (a + b) + b = a := fun a b => by
      ext i; simp only [Pi.add_apply]; linear_combination (b i) * h2
    by_cases hu' : Mn u (a + b)
    · have hv' : ¬ Mn v (C *ᵥ (a + b)) := hno _ (by rw [← hΦ]; exact hab) hu'
      have := notMn_add hv' hva
      rw [← Matrix.mulVec_add, hadd2] at this
      exact this hvb
    · have := notMn_add hu' hub
      rw [hadd2'] at this
      exact this hua
  have hadd2' : ∀ a b : Fin n → K, (a + b) + b = a := fun a b => by
    ext i; simp only [Pi.add_apply]; linear_combination (b i) * h2
  have hfin : Module.finrank K (LinearMap.range Φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range Φ)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  simp only [Module.finrank_fin_fun, Fintype.card_fin] at hrn
  rcases claim with h1 | h1
  · have hle : LinearMap.ker Φ ≤ Submodule.span K {u} := by
      intro y hy
      have hy0 : Φ y = 0 := hy
      obtain ⟨c, hc⟩ := (notMn_iff_smul hu).1 (h1 y hy0)
      rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hu] at this
    omega
  · have hvmem : ∀ c : K, c • v ∈ Submodule.span K (Set.range (![v, v] : Fin 2 → Fin n → K)) :=
      fun c => Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    obtain ⟨t, ht⟩ : ∃ t : Fin n → K, ∀ y, C *ᵥ y ∈
        Submodule.span K (Set.range (![v, C *ᵥ t] : Fin 2 → Fin n → K)) := by
      by_cases hall : ∀ y, Φ y = 0
      · refine ⟨0, fun y => ?_⟩
        obtain ⟨c, hc⟩ := (notMn_iff_smul hv).1 (h1 y (hall y))
        rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · push_neg at hall
        obtain ⟨t, ht⟩ := hall
        have ht1 : Φ t = 1 := (K2_cases hq _).resolve_left ht
        refine ⟨t, fun y => ?_⟩
        rcases K2_cases hq (Φ y) with hy | hy
        · obtain ⟨c, hc⟩ := (notMn_iff_smul hv).1 (h1 y hy)
          rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · have hyt : Φ (y + t) = 0 := by rw [map_add, hy, ht1]; linear_combination h2
          obtain ⟨c, hc⟩ := (notMn_iff_smul hv).1 (h1 _ hyt)
          have : C *ᵥ y = c • v + C *ᵥ t := by
            calc C *ᵥ y = C *ᵥ ((y + t) + t) := by rw [hadd2']
              _ = C *ᵥ (y + t) + C *ᵥ t := Matrix.mulVec_add _ _ _
              _ = _ := by rw [hc]
          rw [this]
          exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.subset_span ⟨1, rfl⟩)
    have hR : LinearMap.range (Matrix.mulVecLin C) ≤
        Submodule.span K (Set.range (![v, C *ᵥ t] : Fin 2 → Fin n → K)) := by
      rintro _ ⟨y, rfl⟩
      exact ht y
    have hRfin : Module.finrank K (LinearMap.range (Matrix.mulVecLin C)) ≤ 2 := by
      refine (Submodule.finrank_mono hR).trans ?_
      exact (finrank_range_le_card (R := K) (![v, C *ᵥ t] : Fin 2 → Fin n → K)).trans (by simp)
    have hker' : LinearMap.ker (Matrix.mulVecLin C) ≤ Submodule.span K {u} := by
      intro w hw
      have hw0 : C *ᵥ w = 0 := by simpa using hw
      obtain ⟨c, hc⟩ := (notMn_iff_smul hu).1 (hker w hw0)
      rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have hkfin := Submodule.finrank_mono hker'
    rw [finrank_span_singleton hu] at hkfin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin C)
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at hrn2
    omega

end CFSG.LeanEval.Ore
