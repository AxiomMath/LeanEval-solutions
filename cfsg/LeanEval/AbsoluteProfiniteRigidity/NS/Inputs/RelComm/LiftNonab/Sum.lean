module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.UnionBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The arithmetic of NS07 Prop 5.1(ii): union bound + `∑ e⁻² < 1`

Abstract form of the final computation: if there are at most `e ^ K` coatoms of index `e`
supplementing `N`, and each `v(M; wⱼ) ≤ |N| · [G:M]^{-σ}` for `j ∈ J` with `K + 2 ≤ |J| σ`, then
some `N`-conjugate tuple of `w` generates `G`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem sum_inv_sq_le (R : ℕ) (hR : 1 ≤ R) :
    ∑ e ∈ Finset.Icc 2 R, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 1 - 1 / (R : ℝ) := by
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ R hR ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast
    have : (1 : ℝ) / ((R : ℝ) + 1) ^ 2 ≤ 1 / R - 1 / ((R : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem exists_gen_of_counts {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {L : ℕ} (w : Fin L → G) (hw : Subgroup.closure (Set.range w) ⊔ N = ⊤) (K : ℕ) (σ : ℝ)
    (J : Subgroup G → Finset (Fin L))
    (hcount : ∀ e : ℕ, Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} ≤ e ^ K)
    (hbound : ∀ M : Subgroup G, IsCoatom M → M ⊔ N = ⊤ → ∀ j ∈ J M,
      (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) ≤
        Nat.card N * (M.index : ℝ) ^ (-σ))
    (hσ0 : 0 ≤ σ)
    (hσ : ∀ M : Subgroup G, IsCoatom M → M ⊔ N = ⊤ → (K : ℝ) + 2 ≤ (J M).card * σ) :
    ∃ a : Fin L → N,
      Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) = ⊤ := by
  classical
  by_contra hcon
  push Not at hcon
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  haveI : Fintype (Subgroup G) := Fintype.ofFinite _
  have h1 := card_nongen_le_sum N w hw
  have h2 : Nat.card {a : Fin L → N //
      Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) ≠ ⊤} =
      Nat.card N ^ L := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hcon), Nat.card_fun]
    simp
  rw [h2] at h1
  set S : Finset (Subgroup G) :=
    Finset.univ.filter (fun M => IsCoatom M ∧ M ⊔ N = ⊤) with hS
  have hfs : ∀ f : Subgroup G → ℕ,
      ∑ᶠ (M : Subgroup G) (_ : IsCoatom M ∧ M ⊔ N = ⊤), f M = ∑ M ∈ S, f M := by
    intro f
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · refine Finset.sum_congr rfl fun M hM => ?_
      have : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hS] using hM
      simp [finsum_eq_if, this]
    · intro M hM
      by_contra hnot
      apply hM
      have : ¬ (IsCoatom M ∧ M ⊔ N = ⊤) := by simpa [hS] using hnot
      simp [finsum_eq_if, this]
  rw [hfs] at h1
  have h1' : ((Nat.card N : ℝ)) ^ L ≤
      ∑ M ∈ S, ∏ j, (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) := by
    exact_mod_cast h1
  have hNpos : (0 : ℝ) < Nat.card N := by exact_mod_cast Nat.card_pos
  have hper : ∀ M ∈ S, ∏ j, (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) ≤
      (Nat.card N : ℝ) ^ L * (M.index : ℝ) ^ (-((K : ℝ) + 2)) := by
    intro M hM
    have hM' : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hS] using hM
    have hi1 : (1 : ℝ) ≤ M.index := by
      have : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hi0 : (0 : ℝ) < M.index := lt_of_lt_of_le one_pos hi1
    calc ∏ j, (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ)
        ≤ ∏ j : Fin L, ((Nat.card N : ℝ) * (if j ∈ J M then (M.index : ℝ) ^ (-σ) else 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => ?_)
          split_ifs with hj
          · exact hbound M hM'.1 hM'.2 j hj
          · rw [mul_one]; exact_mod_cast Finite.card_subtype_le _
      _ = (Nat.card N : ℝ) ^ L * ((M.index : ℝ) ^ (-σ)) ^ (J M).card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem]
          simp
      _ = (Nat.card N : ℝ) ^ L * (M.index : ℝ) ^ (-σ * (J M).card) := by
          congr 1
          rw [← Real.rpow_natCast ((M.index : ℝ) ^ (-σ)) (J M).card, ← Real.rpow_mul hi0.le]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hi1 (by nlinarith [hσ M hM'.1 hM'.2])
  have hsum : ∑ M ∈ S, (M.index : ℝ) ^ (-((K : ℝ) + 2)) ≤ 1 - 1 / (Nat.card G : ℝ) := by
    have hmaps : ∀ M ∈ S, M.index ∈ Finset.Icc 2 (Nat.card G) := by
      intro M hM
      have hM' : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hS] using hM
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M)⟩
      have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h1 : M.index ≠ 1 := fun h => hM'.1.1 (Subgroup.index_eq_one.1 h)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine le_trans (Finset.sum_le_sum fun e he => ?_)
      (sum_inv_sq_le (Nat.card G) Nat.card_pos)
    have he2 : 2 ≤ e := (Finset.mem_Icc.1 he).1
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hcard : (Finset.card {M ∈ S | M.index = e} : ℝ) ≤ (e : ℝ) ^ K := by
      have : Finset.card {M ∈ S | M.index = e} ≤ e ^ K := by
        refine le_trans (le_of_eq ?_) (hcount e)
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext M
        simp [hS, and_assoc]
      exact_mod_cast this
    calc ∑ M ∈ S with M.index = e, (M.index : ℝ) ^ (-((K : ℝ) + 2))
        = (Finset.card {M ∈ S | M.index = e} : ℝ) * (e : ℝ) ^ (-((K : ℝ) + 2)) := by
          rw [Finset.sum_congr rfl (g := fun _ => (e : ℝ) ^ (-((K : ℝ) + 2)))
            (fun M hM => by rw [(Finset.mem_filter.1 hM).2])]
          simp
      _ ≤ (e : ℝ) ^ K * (e : ℝ) ^ (-((K : ℝ) + 2)) := by
          gcongr
      _ = 1 / (e : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add he0]
          have : (K : ℝ) + -((K : ℝ) + 2) = -2 := by ring
          rw [this, Real.rpow_neg he0.le]
          norm_num
  have hGpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hlt : (0 : ℝ) < 1 / (Nat.card G : ℝ) := by positivity
  have hfin : ∑ M ∈ S, ∏ j,
      (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) ≤
      (Nat.card N : ℝ) ^ L * (1 - 1 / (Nat.card G : ℝ)) := by
    refine le_trans (Finset.sum_le_sum hper) ?_
    rw [← Finset.mul_sum]
    gcongr
  have hNL : (0 : ℝ) < (Nat.card N : ℝ) ^ L := by positivity
  nlinarith

end NikolovSegal.RelComm
