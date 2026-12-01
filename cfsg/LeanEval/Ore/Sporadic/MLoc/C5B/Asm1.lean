module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen9

/-!
# C(5B), assembly I: counting lemmas
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- `|A|·|D| ≤ |H|·|Z|` for `A, D ≤ H` with `A ⊓ D ≤ Z` -/
theorem card_mul_le_of_inf_le [Finite G] (A D H Z : Subgroup G) (hAH : A ≤ H) (hDH : D ≤ H)
    (hZ : A ⊓ D ≤ Z) : Nat.card A * Nat.card D ≤ Nat.card H * Nat.card Z := by
  have h1 := Subgroup.relIndex_mul_card A D
  have h2 := Subgroup.relIndex_mul_card A H
  rw [inf_eq_left.2 hAH] at h2
  have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hne : A.relIndex H ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2; exact hH0 h2.symm
  have hle := Subgroup.relIndex_le_of_le_right hDH hne
  have hZc : Nat.card ↥(A ⊓ D) ≤ Nat.card Z := Subgroup.card_le_of_le hZ
  calc Nat.card A * Nat.card D = Nat.card A * (A.relIndex D * Nat.card ↥(A ⊓ D)) := by rw [h1]
    _ ≤ Nat.card A * (A.relIndex H * Nat.card Z) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hZc)
    _ = (A.relIndex H * Nat.card A) * Nat.card Z := by ring
    _ = Nat.card H * Nat.card Z := by rw [h2]

/-- Frattini counting: `G = N·C` gives `|G|·|N ⊓ C| = |N|·|C|` -/
theorem card_mul_card_of_frattini [Finite G] (N C : Subgroup G) [N.Normal]
    (hF : ∀ g : G, ∃ n ∈ N, ∃ c ∈ C, g = n * c) :
    Nat.card G * Nat.card ↥(N ⊓ C) = Nat.card N * Nat.card C := by
  let φ : C →* G ⧸ N := (QuotientGroup.mk' N).comp C.subtype
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn, c, hc, rfl⟩ := hF g
    refine ⟨⟨c, hc⟩, ?_⟩
    show (QuotientGroup.mk c : G ⧸ N) = QuotientGroup.mk (n * c)
    rw [QuotientGroup.eq]
    have h1 : (c : G)⁻¹ * (n * c) = c⁻¹ * n * c⁻¹⁻¹ := by group
    rw [h1]
    exact Subgroup.Normal.conj_mem inferInstance n hn c⁻¹
  have hker : Nat.card φ.ker = Nat.card ↥(N ⊓ C) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1 : G), ?_, x.1.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    · have := x.2
      rw [MonoidHom.mem_ker] at this
      exact (QuotientGroup.eq_one_iff _).1 this
    · rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).2 y.2.1
  have h1 := Subgroup.card_ker_mul_card_range φ
  have hr : Nat.card φ.range = Nat.card (G ⧸ N) := by
    rw [MonoidHom.range_eq_top.2 hsurj]; exact Subgroup.card_top
  rw [hr] at h1
  have h2 := Subgroup.card_mul_index N
  rw [hker] at h1
  have h3 : Nat.card (G ⧸ N) = N.index := rfl
  rw [h3] at h1
  rw [← h2, ← h1]
  ring

end CFSG.LeanEval.Ore.M.C5B
