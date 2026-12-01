module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveACover
public import CFSG.Monster.Existence.BabyW2Classes

/-!
# `L5B`: rank cover for 5-elements of the Baby Monster

Defines `RankBCent s` (an involution of rank `2048`, class `2B_B`, centralises `s`), shows it is invariant under conjugation and under passing to powers coprime to 5, and checks it on the target representatives of the classes of 5-elements.
-/

public section

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster.GMS CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.Monster.B
  CFSG.Monster.B.Pinned CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- an involution of rank 2048 (class `2B_B`) commutes with `s` -/
@[expose] def RankBCent (s : B) : Prop :=
  ∃ W : B, orderOf W = 2 ∧ Matrix.rank (W.val.val - 1) = 2048 ∧ W ∈ Subgroup.centralizer ({s} : Set B)

/-- `RankBCent` is conjugation invariant. -/
theorem rankBCent_conj {s : B} (h : RankBCent s) (c : B) : RankBCent (c * s * c⁻¹) := by
  obtain ⟨W, hW, hr, hs⟩ := h
  refine ⟨c * W * c⁻¹, ?_, ?_, ?_⟩
  · rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact hW
  · rw [CFSG.Monster.Existence.rank_sub_one_of_isConj (X := c * W * c⁻¹) (Y := W)
      (isConj_iff.2 ⟨c⁻¹, by group⟩), hr]
  · rw [Subgroup.mem_centralizer_singleton_iff] at hs ⊢
    calc c * W * c⁻¹ * (c * s * c⁻¹) = c * (W * s) * c⁻¹ := by group
      _ = c * (s * W) * c⁻¹ := by rw [hs]
      _ = c * s * c⁻¹ * (c * W * c⁻¹) := by group

/-- For `s` of order 5 and `k` coprime to 5, `RankBCent (s ^ k)` iff `RankBCent s`. -/
theorem rankBCent_pow_iff {s : B} (hs : s ^ 5 = 1) {k : ℕ} (hk : Nat.Coprime k 5) :
    RankBCent (s ^ k) ↔ RankBCent s := by
  unfold RankBCent
  rw [PcCover.centralizer_pow_eq_of_coprime' (by norm_num) hs hk]

/-- The target representatives of the 5-element classes in `B` all satisfy `RankBCent`. -/
theorem rankBCent_targets : ∀ i ∈ CFSG.KC.BM.PcFive.targets,
    RankBCent (CFSG.KC.BM.PcFive.psi xFive (CFSG.KC.BM.PcFive.qW xFive hFive)
      (CFSG.KC.BM.PcFive.zW xFive hFive) (CFSG.KC.BM.PcFive.dec i)) := by
  intro i hi
  have hi' : i ∈ [1, 660, 30] ∨ i ∈ [3125, 3126, 3127] := by
    simp only [CFSG.KC.BM.PcFive.targets, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  have key : ∀ (W : B) (s : B), W * W = 1 → W ≠ 1 → Matrix.rank (bMat W - 1) = 2048 →
      W * s = s * W → RankBCent s := by
    intro W s hsq hne hrk hcm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ho : orderOf W = 2 := orderOf_eq_prime (by rw [sq]; exact hsq) hne
    exact ⟨W, ho, hrk, Subgroup.mem_centralizer_singleton_iff.2 hcm⟩
  rcases hi' with h | h
  · obtain ⟨W, hsq, hne, hrk, hcm⟩ := Certificates.certificate13626 i h
    exact key W _ hsq hne hrk hcm
  · obtain ⟨W, hsq, hne, hrk, hcm⟩ := Certificates.certificate13627 i h
    exact key W _ hsq hne hrk hcm

/-- every element of order 5 of `B` commutes with a `2B_B` involution (rank `2048`) -/
theorem rankBCent_holds : ∀ s : B, orderOf s = 5 → RankBCent s := by
  obtain ⟨hC, hφ⟩ := Certificates.certificate13624
  obtain ⟨R, F⟩ := Certificates.certificate13625
  have hfin : Finite B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  have hcard : Nat.card B = 5 ^ 6 * 265906014798491276235365154816 := by
    rw [CFSG.RankThree.OddKernel.card_B_eq]
    norm_num
  have hm : ¬ 5 ∣ 265906014798491276235365154816 := by norm_num
  exact CFSG.KC.BM.PcFive.forall_of_census R.pcHyp hφ R.z1 hC hcard hm RankBCent
    (fun x c hx => rankBCent_conj hx c) (fun x hx k hk => rankBCent_pow_iff hx hk)
    (fun j hj => ⟨_, F.2.2.2.1 j hj⟩) (fun m hm => ⟨_, F.2.2.2.2 m hm⟩) rankBCent_targets

end CFSG.LeanEval.Ore.M.L5B
