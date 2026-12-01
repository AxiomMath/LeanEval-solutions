module

public import LeanEval.FiveTransitive.LieCGeo
public import CFSG.ClassicalGroups.Symplectic.ProjectivePerfect
public import CFSG.ClassicalGroups.Symplectic.Simple

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open

set_option synthInstance.maxHeartbeats 200000

theorem sp_index_lower_k {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0) (k : ℕ) (hk : 2 ≤ k)
    (H : Subgroup (StatedSp k K)) (hH : H ≠ ⊤) :
    Nat.card K ^ k + Nat.card K ^ (k - 1) ≤ H.index := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  haveI : Fintype K := Fintype.ofFinite K
  have hq2 : 2 ≤ Nat.card K := Nat.succ_le_of_lt Finite.one_lt_card
  have hq3 : 3 ≤ Nat.card K := by
    by_contra hlt
    have hc : Nat.card K = 2 := by omega
    apply h2
    have h := FiniteField.cast_card_eq_zero K
    rw [← Nat.card_eq_fintype_card, hc] at h
    simpa using h
  have hperf : Group.IsPerfect (StatedSp (k' + 1) K) :=
    CFSG.ClassicalGroups.Symplectic.isPerfect_statedSp _ _ (by
      by_cases h4 : 4 ≤ Nat.card K
      · obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K))
          (n := 4) (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h4)
        exact Or.inl ⟨t, ht⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hsimple : IsSimpleGroup (StatedProj (StatedSp (k' + 1) K)) :=
    CFSG.ClassicalGroups.Symplectic.isSimpleGroup_statedProj_statedSp K (k' + 1) (by omega) (by
      by_cases h4 : 4 ≤ Nat.card K
      · exact Or.inl (Or.inr h4)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  set Z : Subgroup (StatedSp (k' + 1) K) := (StatedScalars (Fin (k' + 1) ⊕ Fin (k' + 1)) K).subgroupOf (StatedSp (k' + 1) K) with hZ
  set N0 : Subgroup (StatedSp (k' + 1) K) := (MulAction.toPermHom (StatedSp (k' + 1) K) ((StatedSp (k' + 1) K) ⧸ H)).ker with hN0
  have hZc : ∀ z ∈ Z, ∀ g : (StatedSp (k' + 1) K), z * g = g * z := by
    intro z hz g
    rw [hZ, Subgroup.mem_subgroupOf, StatedScalars,
      ← Matrix.GeneralLinearGroup.center_eq_range_scalar, Subgroup.mem_center_iff] at hz
    apply Subtype.ext
    exact (hz g).symm
  have hN0H : N0 ≤ H := by
    intro g hg
    have h1 := congrArg (fun p => p ((1 : (StatedSp (k' + 1) K)) : (StatedSp (k' + 1) K) ⧸ H)) (MonoidHom.mem_ker.mp hg)
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one, id] at h1
    have h3 : ((g * 1 : (StatedSp (k' + 1) K)) : (StatedSp (k' + 1) K) ⧸ H) = ((1 : (StatedSp (k' + 1) K)) : (StatedSp (k' + 1) K) ⧸ H) := h1
    have := QuotientGroup.eq.mp h3
    simpa using this
  have hcase : N0 ≤ Z ∨ N0 = ⊤ := by
    have hmapN : (N0.map (QuotientGroup.mk' Z)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective Z)
    haveI := hmapN
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N0.map (QuotientGroup.mk' Z)) with hb | ht
    · left
      intro g hg
      have : QuotientGroup.mk' Z g ∈ N0.map (QuotientGroup.mk' Z) := ⟨g, hg, rfl⟩
      rw [hb, Subgroup.mem_bot] at this
      exact (QuotientGroup.eq_one_iff g).mp this
    · right
      have hdec : ∀ a : (StatedSp (k' + 1) K), ∃ n ∈ N0, ∃ z ∈ Z, a = n * z := by
        intro a
        have : QuotientGroup.mk' Z a ∈ N0.map (QuotientGroup.mk' Z) := by rw [ht]; trivial
        obtain ⟨n, hn, hna⟩ := this
        refine ⟨n, hn, n⁻¹ * a, ?_, by group⟩
        exact QuotientGroup.eq.mp hna
      have hc : ∀ a b : (StatedSp (k' + 1) K), a * b * a⁻¹ * b⁻¹ ∈ N0 := by
        intro a b
        obtain ⟨n1, hn1, z1, hz1, rfl⟩ := hdec a
        obtain ⟨n2, hn2, z2, hz2, rfl⟩ := hdec b
        rw [← QuotientGroup.eq_one_iff (N := N0)]
        have h1 := map_commutatorElement (QuotientGroup.mk' N0) (n1 * z1) (n2 * z2)
        have e1 : QuotientGroup.mk' N0 (n1 * z1) = QuotientGroup.mk' N0 z1 := by
          have : QuotientGroup.mk' N0 n1 = 1 := (QuotientGroup.eq_one_iff n1).mpr hn1
          rw [map_mul, this, one_mul]
        have e2 : QuotientGroup.mk' N0 (n2 * z2) = QuotientGroup.mk' N0 z2 := by
          have : QuotientGroup.mk' N0 n2 = 1 := (QuotientGroup.eq_one_iff n2).mpr hn2
          rw [map_mul, this, one_mul]
        rw [e1, e2, ← map_commutatorElement] at h1
        simp only [commutatorElement_def] at h1
        have h0 : z1 * z2 * z1⁻¹ * z2⁻¹ = 1 := by rw [hZc z1 hz1 z2]; simp [mul_assoc]
        rw [h0, map_one] at h1
        exact h1
      have hcom : commutator (StatedSp (k' + 1) K) ≤ N0 := by
        rw [commutator_def, Subgroup.commutator_def]
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨a, -, b, -, rfl⟩
        simpa [commutatorElement_def] using hc a b
      rw [eq_top_iff, ← hperf.commutator_eq_top]
      exact hcom
  have hN0top : N0 ≠ ⊤ := by
    intro ht
    apply hH
    rw [eq_top_iff, ← ht]
    exact hN0H
  have hZ' : N0 ≤ Z := hcase.resolve_right hN0top
  have hfaith : ∀ g : (StatedSp (k' + 1) K),
      (g : GL (Fin (k' + 1) ⊕ Fin (k' + 1)) K).val *ᵥ e0 k' K = e0 k' K →
      (∀ y : (StatedSp (k' + 1) K) ⧸ H, g • y = y) → g = 1 := by
    intro g hg1 hg2
    have hgN : g ∈ N0 := by
      rw [hN0, MonoidHom.mem_ker]
      ext y
      exact hg2 y
    have hgZ := hZ' hgN
    rw [hZ, Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hgZ
    obtain ⟨c, hc⟩ := hgZ
    have hc' : (g : GL (Fin (k' + 1) ⊕ Fin (k' + 1)) K).val =
        Matrix.scalar (Fin (k' + 1) ⊕ Fin (k' + 1)) (c : K) := by
      rw [← hc]; rfl
    rw [hc'] at hg1
    have h5 := congrFun hg1 (Sum.inl 0)
    simp [e0, Matrix.scalar_apply, Matrix.mulVec_diagonal] at h5
    have : c = 1 := h5
    subst this
    apply Subtype.ext
    rw [← hc]
    simp
  obtain ⟨y, hy⟩ := sp_orbit_bound h2 k' (by omega) (Ω := (StatedSp (k' + 1) K) ⧸ H) hfaith
  have hle : (orbit (StatedSp (k' + 1) K) y).ncard ≤ H.index := by
    have := Set.ncard_le_ncard (Set.subset_univ (orbit (StatedSp (k' + 1) K) y)) Set.finite_univ
    rwa [Set.ncard_univ] at this
  have e : (Nat.card K + 1) * Nat.card K ^ k' =
      Nat.card K ^ (k' + 1) + Nat.card K ^ (k' + 1 - 1) := by
    rw [Nat.add_sub_cancel]; ring
  rw [← e]
  exact hy.trans hle

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
