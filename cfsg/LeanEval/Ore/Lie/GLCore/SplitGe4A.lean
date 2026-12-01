module

public import LeanEval.Ore.Lie.GLCore.SplitGe4A1
public import LeanEval.Ore.Lie.GLCore.SplitGe4Count

/-!
# `split_ge4`, phase A: the functionals
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K] {N : ℕ}

theorem rank_inv_sub {A : Matrix (Fin N) (Fin N) K} (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (hN : 2 ≤ N) (s : K) :
    2 ≤ (A⁻¹ - s • 1).rank := by
  have hdu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdu
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdu
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, sub_zero]
    have := rank_mul_left_inv A⁻¹ A (1 : Matrix (Fin N) (Fin N) K) hAAi
    simp only [Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at this
    omega
  · have hneg : (-s) ≠ 0 := neg_ne_zero.2 hs
    have hss : (-s) * s⁻¹ = -1 := by field_simp
    have hfac : A⁻¹ - s • (1 : Matrix (Fin N) (Fin N) K) =
        ((-s) • A⁻¹) * (A - s⁻¹ • 1) := by
      calc A⁻¹ - s • (1 : Matrix (Fin N) (Fin N) K)
          = (-s) • (1 : Matrix (Fin N) (Fin N) K) - ((-s) * s⁻¹) • A⁻¹ := by
            rw [hss]; simp [sub_eq_add_neg, add_comm]
        _ = (-s) • (1 - s⁻¹ • A⁻¹) := by rw [smul_sub, smul_smul]
        _ = (-s) • (A⁻¹ * A - s⁻¹ • A⁻¹) := by rw [hAiA]
        _ = (-s) • (A⁻¹ * (A - s⁻¹ • 1)) := by rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = ((-s) • A⁻¹) * (A - s⁻¹ • 1) := (Matrix.smul_mul _ _ _).symm
    have hinv : (((-s)⁻¹) • A) * ((-s) • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAAi, inv_mul_cancel₀ hneg, one_smul]
    rw [hfac, rank_mul_left_inv _ _ _ hinv]
    exact hA _


theorem natCard_inf_le_pow [Finite K] (S P : Submodule K (Fin N → K)) (d : ℕ)
    (h : finrank K ↥S ≤ d) : Nat.card ↥(S ⊓ P) ≤ Nat.card K ^ d := by
  rw [natCard_submodule]
  exact Nat.pow_le_pow_right Finite.card_pos
    ((Submodule.finrank_mono inf_le_left).trans h)

theorem finrank_hyp_le {m : Fin N → K} (hm : m ≠ 0) : finrank K ↥(hyp m) + 1 ≤ N := by
  have hne : hyp m ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
    have : (Pi.single i 1 : Fin N → K) ∈ hyp m := by rw [htop]; trivial
    rw [mem_hyp] at this
    simp at this
    exact hi this
  have := Submodule.finrank_lt hne
  simpa using this

/-- Stage 1 of phase A in the case `rank (A - 1) ≥ 3`. -/
theorem stage1_caseI [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (hD3 : 3 ≤ (A - 1).rank)
    (c0 r0 : Fin (2 + n) → K) (hc : c0 ≠ 0) :
    ∃ l1 : Fin (2 + n) → K, l1 ⬝ᵥ c0 ≠ 0 ∧ (∀ β : K, l1 ᵥ* (A - 1) ≠ β • l1) ∧
      (∀ s : K, (A⁻¹ - s • 1).rank ≤ 3 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k ≠ 0) ∧
      (∀ β : K, (A - 1 - β • 1).rank ≤ 3 → l1 ∉ rowSp (A - 1 - β • 1)) ∧
      (∀ a : K, l1 ᵥ* (A - 1) ≠ a • r0) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set q := Nat.card K with hq
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  have hN : 2 ≤ 2 + n := by omega
  let S0 : K → Submodule K (Fin (2 + n) → K) := fun β => if β = 0 then hyp c0 else ⊥
  let S1 : K → Submodule K (Fin (2 + n) → K) := fun β => LinearMap.ker (vm (D - β • 1))
  let S2 : K → Submodule K (Fin (2 + n) → K) := fun s =>
    if (A⁻¹ - s • 1).rank ≤ 3 then rowSp (A⁻¹ - s • 1) else ⊥
  let S3 : K → Submodule K (Fin (2 + n) → K) := fun β =>
    if (D - β • 1).rank ≤ 3 then rowSp (D - β • 1) else ⊥
  let S4 : K → Submodule K (Fin (2 + n) → K) := fun β =>
    if β = 0 then Submodule.comap (vm D) (Submodule.span K {r0}) else ⊥
  have hDb : ∀ β : K, 2 ≤ (D - β • 1).rank := fun β => by
    have := hA (1 + β)
    rwa [add_smul, one_smul, ← sub_sub] at this
  have hTop : Nat.card ↥(⊤ : Submodule K (Fin (2 + n) → K)) = q ^ (2 + n) := by
    rw [natCard_submodule, ← hq]; simp
  have hpow : ∀ (S P : Submodule K (Fin (2 + n) → K)) (d : ℕ), finrank K ↥S ≤ d →
      Nat.card ↥(S ⊓ P) ≤ q ^ d := fun S P d h => by
    have := natCard_inf_le_pow S P d h; rwa [← hq] at this
  have hsumc : ∀ b : ℕ, ∑ β : K, b = q * b := fun b => by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hbot : ∀ P : Submodule K (Fin (2 + n) → K), Nat.card ↥((⊥ : Submodule K (Fin (2 + n) → K)) ⊓ P) - 1 = 0 := by
    intro P
    have := hpow (⊥ : Submodule K (Fin (2 + n) → K)) P 0 (by simp)
    simpa using this
  obtain ⟨v, -, hv⟩ := exists_mem_avoid_fam (m := 5) (fun _ => K) (⊤ : Submodule K (Fin (2 + n) → K))
    (fun j => (![S0, S1, S2, S3, S4] : Fin 5 → K → Submodule K (Fin (2 + n) → K)) j) (by
      rw [Fin.sum_univ_five, hTop]
      change (∑ β : K, (Nat.card ↥(S0 β ⊓ ⊤) - 1)) + (∑ β : K, (Nat.card ↥(S1 β ⊓ ⊤) - 1)) +
        (∑ β : K, (Nat.card ↥(S2 β ⊓ ⊤) - 1)) + (∑ β : K, (Nat.card ↥(S3 β ⊓ ⊤) - 1)) +
        (∑ β : K, (Nat.card ↥(S4 β ⊓ ⊤) - 1)) + 1 < q ^ (2 + n)
      have e0 : ∑ β : K, (Nat.card ↥(S0 β ⊓ ⊤) - 1) ≤ q ^ (n + 1) := by
        calc _ ≤ ∑ β : K, (if β = 0 then q ^ (n + 1) else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [S0, h, if_true]
                have := hpow (hyp c0) ⊤ (n + 1) (by
                  have := finrank_hyp_le hc; omega)
                omega
              · simp only [S0, h, if_false, hbot]; exact le_rfl
          _ = q ^ (n + 1) := by simp
      have e1 : ∑ β : K, (Nat.card ↥(S1 β ⊓ ⊤) - 1) ≤ q * q ^ n := by
        calc _ ≤ ∑ β : K, q ^ n := by
              apply Finset.sum_le_sum
              intro β _
              have := hpow (S1 β) ⊤ n (by
                have h1 := finrank_ker_vm (D - β • 1)
                have h2 := hDb β
                simp only [S1]; omega)
              omega
          _ = q * q ^ n := hsumc _
      have e2 : ∑ β : K, (Nat.card ↥(S2 β ⊓ ⊤) - 1) ≤ q * q ^ 3 := by
        calc _ ≤ ∑ β : K, q ^ 3 := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : (A⁻¹ - β • 1).rank ≤ 3
              · have := hpow (rowSp (A⁻¹ - β • 1)) ⊤ 3 (by
                  rw [finrank_rowSp]; exact h)
                simp only [S2, h, if_true]; omega
              · simp only [S2, h, if_false, hbot]; exact Nat.zero_le _
          _ = q * q ^ 3 := hsumc _
      have e3 : ∑ β : K, (Nat.card ↥(S3 β ⊓ ⊤) - 1) ≤ q * q ^ 3 := by
        calc _ ≤ ∑ β : K, q ^ 3 := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : (D - β • 1).rank ≤ 3
              · have := hpow (rowSp (D - β • 1)) ⊤ 3 (by
                  rw [finrank_rowSp]; exact h)
                simp only [S3, h, if_true]; omega
              · simp only [S3, h, if_false, hbot]; exact Nat.zero_le _
          _ = q * q ^ 3 := hsumc _
      have e4 : ∑ β : K, (Nat.card ↥(S4 β ⊓ ⊤) - 1) ≤ q ^ n := by
        calc _ ≤ ∑ β : K, (if β = 0 then q ^ n else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [S4, h, if_true]
                have := hpow
                  (Submodule.comap (vm D) (Submodule.span K {r0})) ⊤ n (by
                  have h1 := finrank_comap_vm_le D (Submodule.span K {r0})
                  have h2 : finrank K ↥(Submodule.span K {r0} ⊓ rowSp D) ≤ 1 := by
                    refine (Submodule.finrank_mono inf_le_left).trans ?_
                    have := finrank_range_le_card (R := K) (fun _ : Fin 1 => r0)
                    simp only [Set.range_const, Fintype.card_fin] at this
                    exact this
                  omega)
                omega
              · simp only [S4, h, if_false, hbot]; exact le_rfl
          _ = q ^ n := by simp
      have ht : q ^ 4 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
      have hq3 : q * q ^ 3 = q ^ 4 := by ring
      have hqn1 : q ^ (n + 1) = q * q ^ n := by ring
      have hqn2 : q ^ (2 + n) = q ^ 2 * q ^ n := by ring
      rw [hqn2]
      rw [hqn1] at e0
      rw [hq3] at e2 e3
      generalize q ^ n = t at *
      have hq2 : 2 * q + 4 ≤ q ^ 2 := by nlinarith
      have key : (2 * q + 4) * t ≤ q ^ 2 * t := Nat.mul_le_mul_right t hq2
      have ht2 : 2 ≤ t := by nlinarith [Nat.pow_le_pow_left h4 4]
      nlinarith)
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hv 0 0
    show v ∈ (if (0 : K) = 0 then hyp c0 else ⊥)
    rw [if_pos rfl, mem_hyp, dotProduct_comm]; exact h
  · intro β h
    apply hv 1 β
    show v ∈ LinearMap.ker (vm (D - β • 1))
    rw [LinearMap.mem_ker, vm_apply, Matrix.vecMul_sub, h]
    rw [Matrix.vecMul_smul, Matrix.vecMul_one, sub_self]
  · intro s hs
    by_contra hcon
    push Not at hcon
    apply hv 2 s
    show v ∈ (if (A⁻¹ - s • 1).rank ≤ 3 then rowSp (A⁻¹ - s • 1) else ⊥)
    rw [if_pos hs]
    exact mem_rowSp_of_forall_ker _ _ hcon
  · intro β hβ hmem
    apply hv 3 β
    show v ∈ (if (D - β • 1).rank ≤ 3 then rowSp (D - β • 1) else ⊥)
    rw [if_pos hβ]; exact hmem
  · intro a h
    apply hv 4 0
    show v ∈ (if (0 : K) = 0 then Submodule.comap (vm D) (Submodule.span K {r0}) else ⊥)
    rw [if_pos rfl, Submodule.mem_comap, vm_apply, h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self r0)


theorem finrank_ker_vm_add_le {M M' : Matrix (Fin N) (Fin N) K} {c : K} (hc : c ≠ 0)
    (h : M' = M + c • 1) :
    finrank K ↥(LinearMap.ker (vm M)) + finrank K ↥(LinearMap.ker (vm M')) ≤ N := by
  have hbot : LinearMap.ker (vm M) ⊓ LinearMap.ker (vm M') = ⊥ := by
    rw [eq_bot_iff]
    intro m hm
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hm
    rw [LinearMap.mem_ker, vm_apply] at h1 h2
    rw [h, Matrix.vecMul_add, h1, Matrix.vecMul_smul, Matrix.vecMul_one, zero_add] at h2
    have : m = 0 := by
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hc
      · exact h3
    rw [this]; exact Submodule.zero_mem _
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (vm M)) (LinearMap.ker (vm M'))
  rw [hbot] at this
  have h2 : finrank K ↥(LinearMap.ker (vm M) ⊔ LinearMap.ker (vm M')) ≤ N := by
    calc _ ≤ finrank K (Fin N → K) := Submodule.finrank_le _
      _ = N := by simp
  simp at this
  omega

theorem rank_two_unique (hN : 5 ≤ N) {M M' : Matrix (Fin N) (Fin N) K} {c : K} (hc : c ≠ 0)
    (h : M' = M + c • 1) (hM : M.rank = 2) (hM' : M'.rank = 2) : False := by
  have := finrank_ker_vm_add_le hc h
  have h1 := finrank_ker_vm M
  have h2 := finrank_ker_vm M'
  omega


theorem finrank_span_pair_le {V : Type*} [AddCommGroup V] [Module K V] (x y : V) :
    finrank K ↥(Submodule.span K {x, y}) ≤ 2 := by
  classical
  have := finrank_span_finset_le_card (R := K) ({x, y} : Finset V)
  simp only [Finset.coe_insert, Finset.coe_singleton] at this
  exact this.trans (Finset.card_le_two)

theorem finrank_span_single_le {V : Type*} [AddCommGroup V] [Module K V] (x : V) :
    finrank K ↥(Submodule.span K {x}) ≤ 1 := by
  have := finrank_range_le_card (R := K) (fun _ : Fin 1 => x)
  simp only [Set.range_const, Fintype.card_fin] at this
  exact this

theorem finrank_sup_le' {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (s t : Submodule K V) : finrank K ↥(s ⊔ t) ≤ finrank K ↥s + finrank K ↥t := by
  have := Submodule.finrank_sup_add_finrank_inf_eq s t
  omega

/-- Stage 2 of phase A in the case `rank (A - 1) ≥ 3`. -/
theorem stage2_caseI [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (hD3 : 3 ≤ (A - 1).rank)
    (r0 l1 : Fin (2 + n) → K)
    (hd : ∀ β : K, (A - 1 - β • 1).rank ≤ 3 → l1 ∉ rowSp (A - 1 - β • 1)) :
    ∃ l2 : Fin (2 + n) → K,
      l2 ∉ Submodule.span K {l1, l1 ᵥ* (A - 1)} ∧
      (∀ β : K, l2 ᵥ* (A - 1 - β • 1) ∉ Submodule.span K {l1, l1 ᵥ* (A - 1)}) ∧
      l2 ᵥ* (A - 1) ∉ Submodule.span K {r0, l1 ᵥ* (A - 1)} ∧
      (∀ s : K, (A⁻¹ - s • 1).rank ≤ 2 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k = 0 ∧ l2 ⬝ᵥ k ≠ 0) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set q := Nat.card K with hq
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  have hN : 5 ≤ 2 + n := by omega
  have hDb : ∀ β : K, 2 ≤ (D - β • 1).rank := fun β => by
    have := hA (1 + β)
    rwa [add_smul, one_smul, ← sub_sub] at this
  have hBb : ∀ s : K, 2 ≤ (A⁻¹ - s • 1).rank := fun s => rank_inv_sub hdet hA (by omega) s
  let W : Submodule K (Fin (2 + n) → K) := Submodule.span K {l1, l1 ᵥ* D}
  let T0 : K → Submodule K (Fin (2 + n) → K) := fun β => if β = 0 then W else ⊥
  let T1 : K → Submodule K (Fin (2 + n) → K) := fun β => Submodule.comap (vm (D - β • 1)) W
  let T2 : K → Submodule K (Fin (2 + n) → K) := fun β =>
    if β = 0 then Submodule.comap (vm D) (Submodule.span K {r0, l1 ᵥ* D}) else ⊥
  let T3 : K → Submodule K (Fin (2 + n) → K) := fun s =>
    if (A⁻¹ - s • 1).rank ≤ 2 then rowSp (A⁻¹ - s • 1) ⊔ Submodule.span K {l1} else ⊥
  have hsumc : ∀ b : ℕ, ∑ β : K, b = q * b := fun b => by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hpow : ∀ (S P : Submodule K (Fin (2 + n) → K)) (d : ℕ), finrank K ↥S ≤ d →
      Nat.card ↥(S ⊓ P) ≤ q ^ d := fun S P d h => by
    have := natCard_inf_le_pow S P d h; rwa [← hq] at this
  have hTop : Nat.card ↥(⊤ : Submodule K (Fin (2 + n) → K)) = q ^ (2 + n) := by
    rw [natCard_submodule, ← hq]; simp
  have hbot : ∀ P : Submodule K (Fin (2 + n) → K),
      Nat.card ↥((⊥ : Submodule K (Fin (2 + n) → K)) ⊓ P) - 1 = 0 := by
    intro P
    have := hpow (⊥ : Submodule K (Fin (2 + n) → K)) P 0 (by simp)
    simpa using this
  have hcard2 : (Finset.univ.filter (fun β : K => (D - β • 1).rank = 2)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    by_contra hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    refine rank_two_unique hN (c := a - b) (sub_ne_zero.2 hab) ?_ ha hb
    rw [sub_smul]; abel
  obtain ⟨v, -, hv⟩ := exists_mem_avoid_fam (m := 4) (fun _ => K) (⊤ : Submodule K (Fin (2 + n) → K))
    (fun j => (![T0, T1, T2, T3] : Fin 4 → K → Submodule K (Fin (2 + n) → K)) j) (by
      rw [Fin.sum_univ_four, hTop]
      change (∑ β : K, (Nat.card ↥(T0 β ⊓ ⊤) - 1)) + (∑ β : K, (Nat.card ↥(T1 β ⊓ ⊤) - 1)) +
        (∑ β : K, (Nat.card ↥(T2 β ⊓ ⊤) - 1)) + (∑ β : K, (Nat.card ↥(T3 β ⊓ ⊤) - 1)) + 1 <
        q ^ (2 + n)
      have e0 : ∑ β : K, (Nat.card ↥(T0 β ⊓ ⊤) - 1) ≤ q ^ 2 := by
        calc _ ≤ ∑ β : K, (if β = 0 then q ^ 2 else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [T0, h, if_true]
                have := hpow W ⊤ 2 (finrank_span_pair_le _ _)
                omega
              · simp only [T0, h, if_false, hbot]; exact le_rfl
          _ = q ^ 2 := by simp
      have e1 : ∑ β : K, (Nat.card ↥(T1 β ⊓ ⊤) - 1) ≤ q * q ^ n + q ^ (n + 1) := by
        calc _ ≤ ∑ β : K, (q ^ n + (if (D - β • 1).rank = 2 then q ^ (n + 1) else 0)) := by
              apply Finset.sum_le_sum
              intro β _
              have hr := hDb β
              have hk := finrank_ker_vm (D - β • 1)
              have hc := finrank_comap_vm_le (D - β • 1) W
              by_cases h4' : 4 ≤ (D - β • 1).rank
              · have h2 : finrank K ↥(W ⊓ rowSp (D - β • 1)) ≤ 2 :=
                  (Submodule.finrank_mono inf_le_left).trans (finrank_span_pair_le _ _)
                have := hpow (T1 β) ⊤ n (by simp only [T1]; omega)
                have h5 : (D - β • 1).rank ≠ 2 := by omega
                simp only [h5, if_false, add_zero]; omega
              · have hl : l1 ∉ rowSp (D - β • 1) := hd β (by omega)
                have h2 : finrank K ↥(W ⊓ rowSp (D - β • 1)) ≤ 1 := by
                  have hlt : W ⊓ rowSp (D - β • 1) < W := by
                    refine lt_of_le_of_ne inf_le_left ?_
                    intro heq
                    apply hl
                    have : l1 ∈ W ⊓ rowSp (D - β • 1) := by
                      rw [heq]; exact Submodule.subset_span (by simp)
                    exact this.2
                  have := Submodule.finrank_lt_finrank_of_lt hlt
                  have h3 : finrank K ↥W ≤ 2 := finrank_span_pair_le (K := K) l1 (l1 ᵥ* D)
                  omega
                by_cases h5 : (D - β • 1).rank = 2
                · have := hpow (T1 β) ⊤ (n + 1) (by simp only [T1]; omega)
                  simp only [h5, if_true]; omega
                · have := hpow (T1 β) ⊤ n (by simp only [T1]; omega)
                  simp only [h5, if_false, add_zero]; omega
          _ = q * q ^ n + (Finset.univ.filter (fun β : K => (D - β • 1).rank = 2)).card * q ^ (n + 1) := by
              rw [Finset.sum_add_distrib, hsumc, ← Finset.sum_filter]
              simp
          _ ≤ q * q ^ n + 1 * q ^ (n + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard2) _
          _ = _ := by rw [one_mul]
      have e2 : ∑ β : K, (Nat.card ↥(T2 β ⊓ ⊤) - 1) ≤ q ^ (n + 1) := by
        calc _ ≤ ∑ β : K, (if β = 0 then q ^ (n + 1) else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [T2, h, if_true]
                have := hpow (Submodule.comap (vm D) (Submodule.span K {r0, l1 ᵥ* D})) ⊤ (n + 1) (by
                  have h1 := finrank_comap_vm_le D (Submodule.span K {r0, l1 ᵥ* D})
                  have h2 : finrank K ↥(Submodule.span K {r0, l1 ᵥ* D} ⊓ rowSp D) ≤ 2 :=
                    (Submodule.finrank_mono inf_le_left).trans (finrank_span_pair_le _ _)
                  omega)
                omega
              · simp only [T2, h, if_false, hbot]; exact le_rfl
          _ = q ^ (n + 1) := by simp
      have e3 : ∑ β : K, (Nat.card ↥(T3 β ⊓ ⊤) - 1) ≤ q * q ^ 3 := by
        calc _ ≤ ∑ β : K, q ^ 3 := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : (A⁻¹ - β • 1).rank ≤ 2
              · have := hpow (rowSp (A⁻¹ - β • 1) ⊔ Submodule.span K {l1}) ⊤ 3 (by
                  have h1 := finrank_sup_le' (rowSp (A⁻¹ - β • 1)) (Submodule.span K {l1})
                  rw [finrank_rowSp] at h1
                  have := finrank_span_single_le (K := K) l1
                  omega)
                simp only [T3, h, if_true]; omega
              · simp only [T3, h, if_false, hbot]; exact Nat.zero_le _
          _ = q * q ^ 3 := hsumc _
      have ht : q ^ 4 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
      have hq3 : q * q ^ 3 = q ^ 4 := by ring
      have hqn1 : q ^ (n + 1) = q * q ^ n := by ring
      have hqn2 : q ^ (2 + n) = q ^ 2 * q ^ n := by ring
      have hq2t : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [hqn2]
      rw [hqn1] at e1 e2
      rw [hq3] at e3
      generalize q ^ n = t at *
      have hq2 : 3 * q + 4 ≤ q ^ 2 := by nlinarith
      have key : (3 * q + 4) * t ≤ q ^ 2 * t := Nat.mul_le_mul_right t hq2
      have ht2 : 2 ≤ t := by nlinarith [Nat.pow_le_pow_left h4 4]
      nlinarith)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hv 0 0
    show v ∈ (if (0 : K) = 0 then W else ⊥)
    rw [if_pos rfl]; exact h
  · intro β h
    apply hv 1 β
    show v ∈ Submodule.comap (vm (D - β • 1)) W
    exact h
  · intro h
    apply hv 2 0
    show v ∈ (if (0 : K) = 0 then Submodule.comap (vm D) (Submodule.span K {r0, l1 ᵥ* D}) else ⊥)
    rw [if_pos rfl]; exact h
  · intro s hs
    by_contra hcon
    push Not at hcon
    apply hv 3 s
    show v ∈ (if (A⁻¹ - s • 1).rank ≤ 2 then rowSp (A⁻¹ - s • 1) ⊔ Submodule.span K {l1} else ⊥)
    rw [if_pos hs]
    exact mem_rowSp_sup_of_forall_ker _ _ _ hcon


theorem R6_all (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (l1 l2 : Fin (2 + n) → K)
    (c6a : ∀ s : K, (A⁻¹ - s • 1).rank ≤ 3 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k ≠ 0)
    (c6b : ∀ s : K, (A⁻¹ - s • 1).rank ≤ 2 →
      ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k = 0 ∧ l2 ⬝ᵥ k ≠ 0) :
    ∀ s : K, ∃ u1 u2 : Fin (2 + n) → K, l1 ⬝ᵥ u1 = 0 ∧ l2 ⬝ᵥ u1 = 0 ∧ l1 ⬝ᵥ u2 = 0 ∧
      l2 ⬝ᵥ u2 = 0 ∧ LinearIndependent K ![(A⁻¹ - s • 1) *ᵥ u1, (A⁻¹ - s • 1) *ᵥ u2] := by
  intro s
  exact exists_indep_on_U (by omega) _ l1 l2 (rank_inv_sub hdet hA (by omega) s) (c6a s) (c6b s)

theorem R5_of_rank3 (n : ℕ) (D : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hn : 1 ≤ n)
    (hD3 : 3 ≤ D.rank) (l1 l2 : Fin (2 + n) → K) :
    ∃ v w : Fin (2 + n) → K, v ≠ 0 ∧ D *ᵥ w = v ∧ l1 ⬝ᵥ v = 0 ∧ l2 ⬝ᵥ v = 0 := by
  set Rg := LinearMap.range D.mulVecLin with hRg
  set U : Submodule K (Fin (2 + n) → K) := hyp l1 ⊓ hyp l2 with hU
  have h1 : finrank K ↥Rg = D.rank := rfl
  have h2 : 2 + n ≤ finrank K ↥U + 2 := N_le_finrank_inf_hyp l1 l2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq Rg U
  have h4 : finrank K ↥(Rg ⊔ U) ≤ 2 + n := by
    calc _ ≤ finrank K (Fin (2 + n) → K) := Submodule.finrank_le _
      _ = 2 + n := by simp
  have h5 : 1 ≤ finrank K ↥(Rg ⊓ U) := by omega
  have hne : Rg ⊓ U ≠ ⊥ := by
    intro hb; rw [hb] at h5; simp at h5
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨w, hw⟩, hvU⟩ := Submodule.mem_inf.1 hv
  refine ⟨v, w, hv0, hw, ?_, ?_⟩
  · exact (mem_hyp _ _).1 (Submodule.mem_inf.1 hvU).1
  · exact (mem_hyp _ _).1 (Submodule.mem_inf.1 hvU).2


theorem goodL_caseI (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (hD3 : 3 ≤ (A - 1).rank)
    (c0 r0 : Fin (2 + n) → K) (hr : r0 ≠ 0) (l1 l2 : Fin (2 + n) → K)
    (a3 : l1 ⬝ᵥ c0 ≠ 0) (b1 : ∀ β : K, l1 ᵥ* (A - 1) ≠ β • l1)
    (c6a : ∀ s : K, (A⁻¹ - s • 1).rank ≤ 3 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k ≠ 0)
    (e1 : ∀ a : K, l1 ᵥ* (A - 1) ≠ a • r0)
    (p1 : l2 ∉ Submodule.span K {l1, l1 ᵥ* (A - 1)})
    (p2 : ∀ β : K, l2 ᵥ* (A - 1 - β • 1) ∉ Submodule.span K {l1, l1 ᵥ* (A - 1)})
    (p3 : l2 ᵥ* (A - 1) ∉ Submodule.span K {r0, l1 ᵥ* (A - 1)})
    (p4 : ∀ s : K, (A⁻¹ - s • 1).rank ≤ 2 →
      ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k = 0 ∧ l2 ⬝ᵥ k ≠ 0) :
    GoodL A c0 r0 l1 l2 := by
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  have hl1 : l1 ≠ 0 := by
    intro h
    apply b1 0
    rw [h]; simp
  refine ⟨?_, ?_, Or.inl ?_, Or.inl a3, ?_, ?_, R6_all n hn A hdet hA l1 l2 c6a p4⟩
  · -- R0
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hl1, rfl⟩
    · exfalso
      apply p1
      apply Submodule.mem_span_pair.2
      refine ⟨-(b⁻¹ * a), 0, ?_⟩
      have h2 : b • l2 = -(a • l1) := eq_neg_of_add_eq_zero_right hab
      calc (-(b⁻¹ * a)) • l1 + (0 : K) • (l1 ᵥ* D) = b⁻¹ • (-(a • l1)) := by module
        _ = b⁻¹ • (b • l2) := by rw [h2]
        _ = l2 := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  · -- R1
    intro a b hx
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hx
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha; simp
      · exfalso
        simp only [zero_smul, add_zero] at hαβ
        by_cases hβ : β = 0
        · subst hβ
          apply b1 (a⁻¹ * α)
          simp only [zero_smul, add_zero] at hαβ
          calc l1 ᵥ* D = a⁻¹ • (a • (l1 ᵥ* D)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
            _ = (a⁻¹ * α) • l1 := by rw [← hαβ, smul_smul]
        · apply p1
          apply Submodule.mem_span_pair.2
          refine ⟨-(β⁻¹ * α), β⁻¹ * a, ?_⟩
          calc _ = β⁻¹ • (a • (l1 ᵥ* D)) - β⁻¹ • (α • l1) := by module
            _ = β⁻¹ • (β • l2) := by rw [← hαβ]; module
            _ = l2 := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
    · exfalso
      apply p2 (β * b⁻¹)
      apply Submodule.mem_span_pair.2
      refine ⟨b⁻¹ * α, -(b⁻¹ * a), ?_⟩
      have : l2 ᵥ* (A - 1 - (β * b⁻¹) • 1) = l2 ᵥ* D - (β * b⁻¹) • l2 := by
        rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
      rw [this]
      calc (b⁻¹ * α) • l1 + (-(b⁻¹ * a)) • (l1 ᵥ* D)
          = b⁻¹ • (α • l1 - a • (l1 ᵥ* D)) := by module
        _ = b⁻¹ • (b • (l2 ᵥ* D) - β • l2) := by
            congr 1
            linear_combination (exp := 1) hαβ
        _ = _ := by
            rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
            module
  · simpa using b1 0
  · -- R4
    intro hx
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      by_cases ha : a = 0
      · subst ha; simp at hab; exact hr hab.symm
      · apply e1 a⁻¹
        calc l1 ᵥ* D = a⁻¹ • (a • (l1 ᵥ* D)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = a⁻¹ • r0 := by rw [hab]
    · apply p3
      apply Submodule.mem_span_pair.2
      refine ⟨b⁻¹, -(b⁻¹ * a), ?_⟩
      calc b⁻¹ • r0 + (-(b⁻¹ * a)) • (l1 ᵥ* D)
          = b⁻¹ • (a • (l1 ᵥ* D) + b • (l2 ᵥ* D)) + (-(b⁻¹ * a)) • (l1 ᵥ* D) := by rw [hab]
        _ = (b⁻¹ * b) • (l2 ᵥ* D) := by module
        _ = l2 ᵥ* D := by rw [inv_mul_cancel₀ hb, one_smul]
  · exact R5_of_rank3 n D (by omega) hD3 l1 l2


/-- Stage 1 of phase A in the case `rank (A - 1) = 2`. -/
theorem stage1_caseII [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank)
    (c0 r0 : Fin (2 + n) → K) (hc : c0 ≠ 0) :
    ∃ l1 : Fin (2 + n) → K, l1 ⬝ᵥ c0 ≠ 0 ∧ (∀ β : K, l1 ᵥ* (A - 1) ≠ β • l1) ∧
      (∀ s : K, (A⁻¹ - s • 1).rank ≤ 3 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k ≠ 0) ∧
      (∀ a : K, l1 ᵥ* (A - 1) ≠ a • r0) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set q := Nat.card K with hq
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  have hN : 2 ≤ 2 + n := by omega
  let S0 : K → Submodule K (Fin (2 + n) → K) := fun β => if β = 0 then hyp c0 else ⊥
  let S1 : K → Submodule K (Fin (2 + n) → K) := fun β => LinearMap.ker (vm (D - β • 1))
  let S2 : K → Submodule K (Fin (2 + n) → K) := fun s =>
    if (A⁻¹ - s • 1).rank ≤ 3 then rowSp (A⁻¹ - s • 1) else ⊥
  let S4 : K → Submodule K (Fin (2 + n) → K) := fun β =>
    if β = 0 then Submodule.comap (vm D) (Submodule.span K {r0}) else ⊥
  have hDb : ∀ β : K, 2 ≤ (D - β • 1).rank := fun β => by
    have := hA (1 + β)
    rwa [add_smul, one_smul, ← sub_sub] at this
  have hsumc : ∀ b : ℕ, ∑ β : K, b = q * b := fun b => by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hTop : Nat.card ↥(⊤ : Submodule K (Fin (2 + n) → K)) = q ^ (2 + n) := by
    rw [natCard_submodule, ← hq]; simp
  have hpow : ∀ (S P : Submodule K (Fin (2 + n) → K)) (d : ℕ), finrank K ↥S ≤ d →
      Nat.card ↥(S ⊓ P) ≤ q ^ d := fun S P d h => by
    have := natCard_inf_le_pow S P d h; rwa [← hq] at this
  have hbot : ∀ P : Submodule K (Fin (2 + n) → K),
      Nat.card ↥((⊥ : Submodule K (Fin (2 + n) → K)) ⊓ P) - 1 = 0 := by
    intro P
    have := hpow (⊥ : Submodule K (Fin (2 + n) → K)) P 0 (by simp)
    simpa using this
  obtain ⟨v, -, hv⟩ := exists_mem_avoid_fam (m := 4) (fun _ => K) (⊤ : Submodule K (Fin (2 + n) → K))
    (fun j => (![S0, S1, S2, S4] : Fin 4 → K → Submodule K (Fin (2 + n) → K)) j) (by
      rw [Fin.sum_univ_four, hTop]
      change (∑ β : K, (Nat.card ↥(S0 β ⊓ ⊤) - 1)) + (∑ β : K, (Nat.card ↥(S1 β ⊓ ⊤) - 1)) +
        (∑ β : K, (Nat.card ↥(S2 β ⊓ ⊤) - 1)) + (∑ β : K, (Nat.card ↥(S4 β ⊓ ⊤) - 1)) + 1 <
        q ^ (2 + n)
      have e0 : ∑ β : K, (Nat.card ↥(S0 β ⊓ ⊤) - 1) ≤ q ^ (n + 1) := by
        calc _ ≤ ∑ β : K, (if β = 0 then q ^ (n + 1) else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [S0, h, if_true]
                have := hpow (hyp c0) ⊤ (n + 1) (by
                  have := finrank_hyp_le hc; omega)
                omega
              · simp only [S0, h, if_false, hbot]; exact le_rfl
          _ = q ^ (n + 1) := by simp
      have e1 : ∑ β : K, (Nat.card ↥(S1 β ⊓ ⊤) - 1) ≤ q * q ^ n := by
        calc _ ≤ ∑ β : K, q ^ n := by
              apply Finset.sum_le_sum
              intro β _
              have := hpow (S1 β) ⊤ n (by
                have h1 := finrank_ker_vm (D - β • 1)
                have h2 := hDb β
                simp only [S1]; omega)
              omega
          _ = q * q ^ n := hsumc _
      have e2 : ∑ β : K, (Nat.card ↥(S2 β ⊓ ⊤) - 1) ≤ q * q ^ 3 := by
        calc _ ≤ ∑ β : K, q ^ 3 := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : (A⁻¹ - β • 1).rank ≤ 3
              · have := hpow (rowSp (A⁻¹ - β • 1)) ⊤ 3 (by
                  rw [finrank_rowSp]; exact h)
                simp only [S2, h, if_true]; omega
              · simp only [S2, h, if_false, hbot]; exact Nat.zero_le _
          _ = q * q ^ 3 := hsumc _
      have e4 : ∑ β : K, (Nat.card ↥(S4 β ⊓ ⊤) - 1) ≤ q ^ (n + 1) := by
        calc _ ≤ ∑ β : K, (if β = 0 then q ^ (n + 1) else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [S4, h, if_true]
                have := hpow
                  (Submodule.comap (vm D) (Submodule.span K {r0})) ⊤ (n + 1) (by
                  have h1 := finrank_comap_vm_le D (Submodule.span K {r0})
                  have h2 : finrank K ↥(Submodule.span K {r0} ⊓ rowSp D) ≤ 1 :=
                    (Submodule.finrank_mono inf_le_left).trans (finrank_span_single_le _)
                  have h3 := finrank_ker_vm D
                  have h5 := hDb 0
                  simp only [zero_smul, sub_zero] at h5
                  omega)
                omega
              · simp only [S4, h, if_false, hbot]; exact le_rfl
          _ = q ^ (n + 1) := by simp
      have ht : q ^ 4 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
      have hq3 : q * q ^ 3 = q ^ 4 := by ring
      have hqn1 : q ^ (n + 1) = q * q ^ n := by ring
      have hqn2 : q ^ (2 + n) = q ^ 2 * q ^ n := by ring
      rw [hqn2]
      rw [hqn1] at e0 e4
      rw [hq3] at e2
      generalize q ^ n = t at *
      have hq2 : 3 * q + 3 ≤ q ^ 2 := by nlinarith
      have key : (3 * q + 3) * t ≤ q ^ 2 * t := Nat.mul_le_mul_right t hq2
      have ht2 : 2 ≤ t := by nlinarith [Nat.pow_le_pow_left h4 4]
      nlinarith)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hv 0 0
    show v ∈ (if (0 : K) = 0 then hyp c0 else ⊥)
    rw [if_pos rfl, mem_hyp, dotProduct_comm]; exact h
  · intro β h
    apply hv 1 β
    show v ∈ LinearMap.ker (vm (D - β • 1))
    rw [LinearMap.mem_ker, vm_apply, Matrix.vecMul_sub, h]
    rw [Matrix.vecMul_smul, Matrix.vecMul_one, sub_self]
  · intro s hs
    by_contra hcon
    push Not at hcon
    apply hv 2 s
    show v ∈ (if (A⁻¹ - s • 1).rank ≤ 3 then rowSp (A⁻¹ - s • 1) else ⊥)
    rw [if_pos hs]
    exact mem_rowSp_of_forall_ker _ _ hcon
  · intro a h
    apply hv 3 0
    show v ∈ (if (0 : K) = 0 then Submodule.comap (vm D) (Submodule.span K {r0}) else ⊥)
    rw [if_pos rfl, Submodule.mem_comap, vm_apply, h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self r0)


/-- Stage 2 of phase A in the case `rank (A - 1) = 2`: `l2` lies in the left kernel of `A - 1`. -/
theorem stage2_caseII [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (hD2 : (A - 1).rank ≤ 2)
    (l1 : Fin (2 + n) → K) (hb : ∀ β : K, l1 ᵥ* (A - 1) ≠ β • l1) :
    ∃ l2 : Fin (2 + n) → K, l2 ᵥ* (A - 1) = 0 ∧
      l2 ∉ Submodule.span K {l1, l1 ᵥ* (A - 1)} ∧
      (∀ s : K, (A⁻¹ - s • 1).rank ≤ 2 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k = 0 ∧ l2 ⬝ᵥ k ≠ 0) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set q := Nat.card K with hq
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  have hN : 5 ≤ 2 + n := by omega
  have hBb : ∀ s : K, 2 ≤ (A⁻¹ - s • 1).rank := fun s => rank_inv_sub hdet hA (by omega) s
  let P : Submodule K (Fin (2 + n) → K) := LinearMap.ker (vm D)
  let W : Submodule K (Fin (2 + n) → K) := Submodule.span K {l1, l1 ᵥ* D}
  let U0 : K → Submodule K (Fin (2 + n) → K) := fun β => if β = 0 then W else ⊥
  let U1 : K → Submodule K (Fin (2 + n) → K) := fun s =>
    if (A⁻¹ - s • 1).rank ≤ 2 then rowSp (A⁻¹ - s • 1) ⊔ Submodule.span K {l1} else ⊥
  have hsumc : ∀ b : ℕ, ∑ β : K, b = q * b := fun b => by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hpow : ∀ (S P : Submodule K (Fin (2 + n) → K)) (d : ℕ), finrank K ↥S ≤ d →
      Nat.card ↥(S ⊓ P) ≤ q ^ d := fun S P d h => by
    have := natCard_inf_le_pow S P d h; rwa [← hq] at this
  have hbot : ∀ P : Submodule K (Fin (2 + n) → K),
      Nat.card ↥((⊥ : Submodule K (Fin (2 + n) → K)) ⊓ P) - 1 = 0 := by
    intro P
    have := hpow (⊥ : Submodule K (Fin (2 + n) → K)) P 0 (by simp)
    simpa using this
  have hcard2 : (Finset.univ.filter (fun s : K => (A⁻¹ - s • 1).rank = 2)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb'
    by_contra hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
    refine rank_two_unique (by omega) (c := a - b) (sub_ne_zero.2 hab) ?_ ha hb'
    rw [sub_smul]; abel
  have hPd : n ≤ finrank K ↥P := by
    have h1 : finrank K ↥P + D.rank = 2 + n := finrank_ker_vm D
    omega
  have hPcard : q ^ n ≤ Nat.card ↥P := by
    rw [natCard_submodule P, ← hq]; exact Nat.pow_le_pow_right (by omega) hPd
  obtain ⟨v, hvP, hv⟩ := exists_mem_avoid_fam (m := 2) (fun _ => K) P
    (fun j => (![U0, U1] : Fin 2 → K → Submodule K (Fin (2 + n) → K)) j) (by
      rw [Fin.sum_univ_two]
      change (∑ β : K, (Nat.card ↥(U0 β ⊓ P) - 1)) + (∑ β : K, (Nat.card ↥(U1 β ⊓ P) - 1)) + 1 <
        Nat.card ↥P
      have e0 : ∑ β : K, (Nat.card ↥(U0 β ⊓ P) - 1) ≤ q := by
        calc _ ≤ ∑ β : K, (if β = 0 then q else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : β = 0
              · simp only [U0, h, if_true]
                have hl1P : l1 ∉ P := by
                  intro hmem
                  apply hb 0
                  rw [zero_smul]
                  exact hmem
                have hlt : W ⊓ P < W := by
                  refine lt_of_le_of_ne inf_le_left ?_
                  intro heq
                  apply hl1P
                  have : l1 ∈ W ⊓ P := by
                    rw [heq]; exact Submodule.subset_span (by simp)
                  exact this.2
                have h1 := Submodule.finrank_lt_finrank_of_lt hlt
                have h2 : finrank K ↥W ≤ 2 := finrank_span_pair_le _ _
                have hfr : finrank K ↥(W ⊓ P) ≤ 1 := by omega
                have h3 : Nat.card ↥(W ⊓ P) ≤ q ^ 1 := by
                  rw [natCard_submodule (W ⊓ P), ← hq]
                  exact Nat.pow_le_pow_right (by omega) hfr
                rw [pow_one] at h3
                omega
              · simp only [U0, h, if_false, hbot]; exact le_rfl
          _ = q := by simp
      have e1 : ∑ β : K, (Nat.card ↥(U1 β ⊓ P) - 1) ≤ q ^ 3 := by
        calc _ ≤ ∑ β : K, (if (A⁻¹ - β • 1).rank = 2 then q ^ 3 else 0) := by
              apply Finset.sum_le_sum
              intro β _
              by_cases h : (A⁻¹ - β • 1).rank ≤ 2
              · have h5 : (A⁻¹ - β • 1).rank = 2 := by have := hBb β; omega
                have := hpow (rowSp (A⁻¹ - β • 1) ⊔ Submodule.span K {l1}) P 3 (by
                  have h1 := finrank_sup_le' (rowSp (A⁻¹ - β • 1)) (Submodule.span K {l1})
                  rw [finrank_rowSp] at h1
                  have := finrank_span_single_le (K := K) l1
                  omega)
                rw [if_pos h5]
                simp only [U1, h, if_true]; omega
              · have h5 : (A⁻¹ - β • 1).rank ≠ 2 := fun h2 => h (by omega)
                rw [if_neg h5]
                simp only [U1, h, if_false, hbot]; exact le_rfl
          _ = (Finset.univ.filter (fun s : K => (A⁻¹ - s • 1).rank = 2)).card * q ^ 3 := by
              rw [← Finset.sum_filter]; simp
          _ ≤ 1 * q ^ 3 := Nat.mul_le_mul_right _ hcard2
          _ = q ^ 3 := one_mul _
      have hq4 : q ^ 4 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
      have h44 : 4 ≤ q := h4
      have : q + q ^ 3 + 1 < q ^ 4 := by nlinarith [Nat.pow_le_pow_left h4 3]
      omega)
  refine ⟨v, ?_, ?_, ?_⟩
  · have := (LinearMap.mem_ker.1 hvP)
    simpa using this
  · intro h
    apply hv 0 0
    show v ∈ (if (0 : K) = 0 then W else ⊥)
    rw [if_pos rfl]; exact h
  · intro s hs
    by_contra hcon
    push Not at hcon
    apply hv 1 s
    show v ∈ (if (A⁻¹ - s • 1).rank ≤ 2 then rowSp (A⁻¹ - s • 1) ⊔ Submodule.span K {l1} else ⊥)
    rw [if_pos hs]
    exact mem_rowSp_sup_of_forall_ker _ _ _ hcon


theorem N_le_finrank_hyp_single (m : Fin N → K) : N ≤ finrank K ↥(hyp m) + 1 := by
  let f : (Fin N → K) →ₗ[K] K := dotProductEquiv K (Fin N) m
  have h := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank K (LinearMap.range f) ≤ 1 := by
    calc _ ≤ finrank K K := Submodule.finrank_le _
      _ = 1 := by simp
  have : LinearMap.ker f = hyp m := rfl
  rw [this] at h
  simp at h
  omega

theorem goodL_caseII (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (hD2 : (A - 1).rank = 2)
    (c0 r0 : Fin (2 + n) → K) (hr : r0 ≠ 0) (l1 l2 : Fin (2 + n) → K)
    (a3 : l1 ⬝ᵥ c0 ≠ 0) (b1 : ∀ β : K, l1 ᵥ* (A - 1) ≠ β • l1)
    (c6a : ∀ s : K, (A⁻¹ - s • 1).rank ≤ 3 → ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k ≠ 0)
    (e1 : ∀ a : K, l1 ᵥ* (A - 1) ≠ a • r0)
    (q2 : l2 ᵥ* (A - 1) = 0)
    (q1 : l2 ∉ Submodule.span K {l1, l1 ᵥ* (A - 1)})
    (q3 : ∀ s : K, (A⁻¹ - s • 1).rank ≤ 2 →
      ∃ k, (A⁻¹ - s • 1) *ᵥ k = 0 ∧ l1 ⬝ᵥ k = 0 ∧ l2 ⬝ᵥ k ≠ 0) :
    GoodL A c0 r0 l1 l2 := by
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  have hl1 : l1 ≠ 0 := by
    intro h
    apply b1 0
    rw [h]; simp
  have hT1 : l1 ᵥ* D ≠ 0 := by simpa using b1 0
  have hl2 : l2 ≠ 0 := by
    intro h; apply q1; rw [h]; exact Submodule.zero_mem _
  refine ⟨?_, ?_, Or.inl hT1, Or.inl a3, ?_, ?_, R6_all n hn A hdet hA l1 l2 c6a q3⟩
  · -- R0
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a • (l1 ᵥ* D) = 0 := by
      have := congrArg (fun x => x ᵥ* D) hab
      simpa [Matrix.add_vecMul, Matrix.smul_vecMul, q2] using this
    have ha : a = 0 := (smul_eq_zero.1 h1).resolve_right hT1
    subst ha
    simp only [zero_smul, zero_add] at hab
    exact ⟨rfl, (smul_eq_zero.1 hab).resolve_right hl2⟩
  · -- R1
    intro a b hx
    rw [q2, smul_zero, add_zero] at hx ⊢
    by_cases ha : a = 0
    · subst ha; simp
    · exfalso
      obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hx
      by_cases hβ : β = 0
      · subst hβ
        apply b1 (a⁻¹ * α)
        simp only [zero_smul, add_zero] at hαβ
        calc l1 ᵥ* D = a⁻¹ • (a • (l1 ᵥ* D)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = (a⁻¹ * α) • l1 := by rw [← hαβ, smul_smul]
      · apply q1
        apply Submodule.mem_span_pair.2
        refine ⟨-(β⁻¹ * α), β⁻¹ * a, ?_⟩
        calc _ = β⁻¹ • (a • (l1 ᵥ* D)) - β⁻¹ • (α • l1) := by module
          _ = β⁻¹ • (β • l2) := by rw [← hαβ]; module
          _ = l2 := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
  · -- R4
    intro hx
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    rw [q2, smul_zero, add_zero] at hab
    by_cases ha : a = 0
    · subst ha; simp at hab; exact hr hab.symm
    · apply e1 a⁻¹
      calc l1 ᵥ* D = a⁻¹ • (a • (l1 ᵥ* D)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • r0 := by rw [hab]
  · -- R5
    have hex : ∃ w, (l1 ᵥ* D) ⬝ᵥ w = 0 ∧ D *ᵥ w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hle : hyp (l1 ᵥ* D) ≤ LinearMap.ker D.mulVecLin := fun w hw => by
        exact hcon w ((mem_hyp _ _).1 hw)
      have h1 := Submodule.finrank_mono hle
      have h2 := N_le_finrank_hyp_single (l1 ᵥ* D)
      have h3 := finrank_ker_mulVecLin D
      omega
    obtain ⟨w, hw1, hw2⟩ := hex
    refine ⟨D *ᵥ w, w, hw2, rfl, ?_, ?_⟩
    · rw [Matrix.dotProduct_mulVec]; exact hw1
    · rw [Matrix.dotProduct_mulVec, q2]; simp


/-- Phase A. -/
theorem exists_goodL [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1) (hA : ∀ c : K, 2 ≤ (A - c • 1).rank)
    (c0 r0 : Fin (2 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ l1 l2, GoodL A c0 r0 l1 l2 := by
  have hD : 2 ≤ (A - 1).rank := by simpa using hA 1
  by_cases hD3 : 3 ≤ (A - 1).rank
  · obtain ⟨l1, a3, b1, c6a, hd, e1⟩ := stage1_caseI h4 n hn A hdet hA hD3 c0 r0 hc
    obtain ⟨l2, p1, p2, p3, p4⟩ := stage2_caseI h4 n hn A hdet hA hD3 r0 l1 hd
    exact ⟨l1, l2, goodL_caseI n hn A hdet hA hD3 c0 r0 hr l1 l2 a3 b1 c6a e1 p1 p2 p3 p4⟩
  · have hD2 : (A - 1).rank = 2 := by omega
    obtain ⟨l1, a3, b1, c6a, e1⟩ := stage1_caseII h4 n hn A hdet hA c0 r0 hc
    obtain ⟨l2, q2, q1, q3⟩ := stage2_caseII h4 n hn A hdet hA (by omega) l1 b1
    exact ⟨l1, l2, goodL_caseII n hn A hdet hA hD2 c0 r0 hr l1 l2 a3 b1 c6a e1 q2 q1 q3⟩

end CFSG.LeanEval.Ore.GLCore
