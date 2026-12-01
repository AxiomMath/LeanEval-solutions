module

public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Arithmetic for the product-type bound (NS07 §5, end of proof of Prop 5.1(ii)) -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- If `M ⊔ N = ⊤` with `N` normal, `|N| = |M ∩ N| · [G : M]`. -/
theorem card_mul_index_subgroupOf {G : Type u} [Group G] (M N : Subgroup G) [N.Normal]
    (hMN : M ⊔ N = ⊤) :
    Nat.card (M.subgroupOf N) * M.index = Nat.card N := by
  have h := Subgroup.card_mul_index (M.subgroupOf N)
  have hi : (M.subgroupOf N).index = M.index := by
    unfold Subgroup.index
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun n : N => (QuotientGroup.mk (n : G) : G ⧸ M)) ?_) ⟨?_, ?_⟩)
    · intro a b hab
      have : a⁻¹ * b ∈ M.subgroupOf N := QuotientGroup.leftRel_apply.1 hab
      rw [Subgroup.mem_subgroupOf] at this
      exact QuotientGroup.eq.2 (by simpa using this)
    · intro a b
      refine Quotient.inductionOn₂ a b fun a b hab => ?_
      have : (a : G)⁻¹ * b ∈ M := QuotientGroup.eq.1 hab
      exact Quotient.sound (QuotientGroup.leftRel_apply.2 (by
        rw [Subgroup.mem_subgroupOf]; simpa using this))
    · intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hg : g⁻¹ ∈ M ⊔ N := by rw [hMN]; trivial
        obtain ⟨m, hm, k, hk, hmk⟩ := Subgroup.mem_sup_of_normal_right.1 hg
        refine ⟨Quotient.mk'' ⟨k⁻¹, N.inv_mem hk⟩, ?_⟩
        show (QuotientGroup.mk (k⁻¹ : G) : G ⧸ M) = QuotientGroup.mk g
        refine QuotientGroup.eq.2 ?_
        have : g = k⁻¹ * m⁻¹ := by
          rw [← mul_inv_rev, hmk]; simp
        rw [this]
        simpa using M.inv_mem hm
  rw [hi] at h
  exact h

/-- Real-exponent arithmetic. -/
theorem arith_bound (u b n p m idx R : ℕ) (hb : 1 ≤ b) (hbu : b ≤ u) (hp : 2 * p + m ≤ 2 * n)
    (hn : 0 < n) (hidx1 : 1 ≤ idx) (hidx : idx * b ^ n ≤ u ^ n) (hR : R ≤ u ^ p * b ^ (n - p)) :
    (R : ℝ) ≤ ((u ^ n : ℕ) : ℝ) * (idx : ℝ) ^ (-((m : ℝ) / (2 * n))) := by
  have hpn : p ≤ n := by omega
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hU : (b : ℝ) ≤ u := by exact_mod_cast hbu
  have hidxR : (0 : ℝ) < idx := by exact_mod_cast hidx1
  set r : ℝ := (u : ℝ) / b with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hB]; linarith
  have hidx_le : (idx : ℝ) ≤ r ^ n := by
    rw [hr, div_pow, le_div_iff₀ (pow_pos hB n)]
    exact_mod_cast hidx
  set e : ℝ := (m : ℝ) / (2 * n) with he
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he0 : 0 ≤ e := by positivity
  have h1 : (idx : ℝ) ^ e ≤ r ^ ((n - p : ℕ) : ℝ) := by
    calc (idx : ℝ) ^ e ≤ (r ^ n) ^ e := Real.rpow_le_rpow hidxR.le hidx_le he0
      _ = r ^ ((n : ℝ) * e) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ r ^ ((n - p : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hr1
        have : (2 * p + m : ℝ) ≤ 2 * n := by exact_mod_cast hp
        rw [Nat.cast_sub hpn, he]
        field_simp
        linarith
  have h2 : (R : ℝ) * (idx : ℝ) ^ e ≤ ((u ^ n : ℕ) : ℝ) := by
    have hR' : (R : ℝ) ≤ (u : ℝ) ^ p * (b : ℝ) ^ (n - p) := by exact_mod_cast hR
    calc (R : ℝ) * (idx : ℝ) ^ e ≤ ((u : ℝ) ^ p * (b : ℝ) ^ (n - p)) * r ^ (n - p) := by
          rw [Real.rpow_natCast] at h1
          exact mul_le_mul hR' h1 (by positivity) (by positivity)
      _ = ((u ^ n : ℕ) : ℝ) := by
          rw [hr, div_pow]
          push_cast
          rw [← Nat.sub_add_cancel hpn] at *
          field_simp
          rw [← pow_add]
          congr 1
          omega
  rw [Real.rpow_neg hidxR.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hidxR e)]
  exact h2

end NikolovSegal.RelComm
