module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2LowerN
public import LeanEval.Ore.Lie.F4.GaussH2RaiseN2
public import LeanEval.Ore.Lie.F4.GaussH2GenGrpE2

/-!
# H2′ base case without `UnitStr` (every characteristic)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem base_caseN [Finite K] (hq : H2q τ < Nat.card K)
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K))
    (hΔ : bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0) :
    ∃ (kk : adjointGroup τ K) (i : Fin τ.rank),
      GoodAt ((kk * g * kk⁻¹ : adjointGroup τ K).1 : ModGL τ K) {i} := by
  classical
  obtain ⟨t, ht, cm, cp, hz⟩ := cell_decomp_torus g.2 hΔ
  have hq3 : 3 < Nat.card K := by
    have : 3 ≤ H2q τ := three_le_H2q τ
    omega
  have hVn : (nLong K)⁻¹ * uProd K cm * nLong K ∈ negUnipotent τ K :=
    conj_mem_negUnipotent (uProd_mem_posUnipotent cm)
  have hUp : uProd K cp ∈ posUnipotent τ K := uProd_mem_posUnipotent cp
  set V := (nLong K)⁻¹ * uProd K cm * nLong K with hVdef
  set U := uProd K cp with hUdef
  suffices hG : Goal (g.1 : ModGL τ K) by
    obtain ⟨kk, hkk, i, hgood⟩ := hG
    exact ⟨⟨kk, hkk⟩, i, hgood⟩
  by_contra hGoal
  have hdeg : ∀ j : Fin τ.rank, Coord τ K j U 0 ∧ V ∈ NegRad τ K j ∧
      ∀ x, t⁻¹ * xUnit τ K j x * t⁻¹⁻¹ = xUnit τ K j x := by
    intro j
    obtain ⟨c, n, hn, hVd⟩ := negUnipotent_decomp j hVn
    obtain ⟨b, hb⟩ := Coord.exists (k := j) hUp
    obtain ⟨ε', hε'⟩ := (torus_conj_xy j (inv_mem ht)).1
    by_cases hnd : ¬ (b = 0 ∧ c = 0 ∧ (ε' : K) = 1)
    · exfalso
      obtain ⟨kk, hkk, hgood⟩ := fix_nondegenerate hq3 j ht hn hVd hb ε' hε' hnd
      rw [hz] at hGoal
      exact hGoal ⟨kk, hkk, j, hgood⟩
    · push Not at hnd
      obtain ⟨hb0, hc0, hε1⟩ := hnd
      refine ⟨by rw [hb0] at hb; exact hb, ?_, fun x => ?_⟩
      · rw [hVd, hc0, yUnit_zero, one_mul]; exact hn
      · rw [hε' x, hε1]; simp
  have ht1 : t = 1 := by
    exact torus_eq_one_of_commute ht (fun j x => (hdeg j).2.2 x)
  have hU0 : ∀ j, Coord τ K j U 0 := fun j => (hdeg j).1
  have hV0 : ∀ j, V ∈ NegRad τ K j := fun j => (hdeg j).2.1
  rw [ht1] at hz
  by_cases hU1 : U = 1
  · by_cases hV1 : V = 1
    · apply hg
      have : g = 1 := Subtype.ext (by rw [hz, hU1, hV1]; simp)
      rw [this]; exact one_mem _
    · obtain ⟨n, hn⟩ := exists_not_lowers hV1
      obtain ⟨m, hm1, -, hA, hne⟩ := exists_exact_level_low (lowersHt_one_of_neg hVn) n hn
      apply hGoal
      rw [hz, hU1]
      exact raiseV_goalN (fun A h1 h2 => gen_E_grp A h1 h2) hq m V hVn hA hne hm1
  · obtain ⟨n, hn⟩ := exists_not_raises hU1
    obtain ⟨m, hm1, -, hA, hne⟩ := exists_exact_level (raisesHt_one_of_pos hUp) n hn
    apply hGoal
    rw [hz]
    exact lowerU_goalN hq m V U hVn hUp hA hne hm1

end CFSG.LeanEval.Ore.Chev
