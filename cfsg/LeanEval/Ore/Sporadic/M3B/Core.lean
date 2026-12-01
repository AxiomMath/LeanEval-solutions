module

public import LeanEval.Ore.Sporadic.M3B.Main
public import LeanEval.Ore.Sporadic.M3B.Rho
public import CFSG.GroupTheory.BaerSuzuki.Helpers
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBCQ

/-!
# `H3B_core`: `Q` is the 3-core of `C(tbw)` and is self-centralising there

From `C(tbw) = H0` (P18), `ker ρ = Q` (P11) and `hNormal3` (P10′): a normal 3-subgroup of
`ρ(H0)` avoiding `-1` is trivial, so `O₃(C)` maps into `ker ρ = Q`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

theorem QQ_le_C : QQ ≤ Subgroup.centralizer ({tbw} : Set Gmat) := by
  rw [QQ, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr (tbq_mul_tbw i)

theorem QQ_le_H0 : QQ ≤ H0 := le_inf QQ_le_tbL QQ_le_C

theorem actMat_eq_one_of_comm {g : Gmat} (hg : ∀ i, g * tbq i = tbq i * g) :
    CommData.actMat 3 tbq tbw tbM g = 1 := by
  have e : ∀ i, g⁻¹ * tbq i * g = (1 : Gmat)⁻¹ * tbq i * 1 := fun i => by
    rw [inv_one, one_mul, mul_one, mul_assoc, ← hg i, ← mul_assoc, inv_mul_cancel, one_mul]
  have h1 := tbCommData.actMat_one
  unfold CommData.actMat at h1 ⊢
  simp only [e]
  exact h1

/-- an element of `H0` centralising `Q` is in `ker ρ` -/
theorem rhoH0_eq_one_of_comm (g : H0) (hg : ∀ i, (g : Gmat) * tbq i = tbq i * g) :
    rhoH0 g = 1 := by
  apply Units.ext
  have h := actMat_eq_one_of_comm hg
  rw [Units.val_one, ← h, rhoH0_apply g g.2.1, coe_rhoL]

theorem neg_one_ne_one_GL : (-1 : GL (Fin 12) (ZMod 3)) ≠ 1 := by
  intro h
  have := congrArg (fun A : GL (Fin 12) (ZMod 3) => (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) 0 0) h
  simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at this
  exact absurd this (by decide)

/-- **H3B_core**. -/
theorem H3B_core (hC : Subgroup.centralizer ({tbw} : Set Gmat) = H0)
    (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hN3 : ∀ N : Subgroup rhoH0.range, N.Normal → (∀ x ∈ N, (x : GL (Fin 12) (ZMod 3)) ≠ -1) →
      ¬ 3 ∣ Nat.card N) :
    (CFSG.pCore 3 (Subgroup.centralizer ({tbw} : Set Gmat))).map (Subgroup.subtype _) = QQ ∧
      ∀ g ∈ Subgroup.centralizer ({tbw} : Set Gmat), (∀ r ∈ QQ, g * r = r * g) → g ∈ QQ := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hker' : ∀ g : H0, rhoH0 g = 1 → (g : Gmat) ∈ QQ := fun g h => by
    have : g ∈ rhoH0.ker := h
    rw [hker] at this; exact this
  rw [hC]
  refine ⟨le_antisymm ?_ ?_, fun g hg hc => ?_⟩
  · -- `O₃(H0) ≤ Q`
    have hPn : (CFSG.pCore 3 H0).Normal := CFSG.pCore_normal
    have hPp : IsPGroup 3 (CFSG.pCore 3 H0) := CFSG.pCore_isPGroup
    have hNn : ((CFSG.pCore 3 H0).map rhoH0.rangeRestrict).Normal :=
      hPn.map _ (MonoidHom.rangeRestrict_surjective _)
    have hNp : IsPGroup 3 ((CFSG.pCore 3 H0).map rhoH0.rangeRestrict) := hPp.map _
    have hN1 : ∀ x ∈ (CFSG.pCore 3 H0).map rhoH0.rangeRestrict,
        (x : GL (Fin 12) (ZMod 3)) ≠ -1 := by
      intro x hx hx1
      obtain ⟨k, hk⟩ := hNp ⟨x, hx⟩
      have h3 : (x : GL (Fin 12) (ZMod 3)) ^ 3 ^ k = 1 := by
        have := congrArg (fun z : ((CFSG.pCore 3 H0).map rhoH0.rangeRestrict) =>
          ((z : rhoH0.range) : GL (Fin 12) (ZMod 3))) hk
        simpa using this
      rw [hx1] at h3
      have hodd : Odd (3 ^ k) := Odd.pow (by decide)
      rw [hodd.neg_one_pow] at h3
      exact neg_one_ne_one_GL h3
    have hNbot : (CFSG.pCore 3 H0).map rhoH0.rangeRestrict = ⊥ := by
      obtain ⟨k, hk⟩ := hNp.exists_card_eq
      have h3 := hN3 _ hNn hN1
      rcases k with _ | k
      · exact Subgroup.eq_bot_of_card_eq _ (by simpa using hk)
      · exact absurd (hk ▸ dvd_pow_self 3 (Nat.succ_ne_zero k)) h3
    rintro _ ⟨x, hx, rfl⟩
    have hxN : rhoH0.rangeRestrict x ∈ (CFSG.pCore 3 H0).map rhoH0.rangeRestrict := ⟨x, hx, rfl⟩
    rw [hNbot, Subgroup.mem_bot] at hxN
    exact hker' x (by simpa using congrArg Subtype.val hxN)
  · -- `Q ≤ O₃(H0)`
    have hn : (QQ.subgroupOf H0).Normal := ⟨fun a ha c => by
      rw [Subgroup.mem_subgroupOf] at ha ⊢
      have := tbL_conj (c : Gmat)⁻¹ (tbL.inv_mem c.2.1) _ ha
      simpa using this⟩
    have hp : IsPGroup 3 (QQ.subgroupOf H0) := IsPGroup.of_card (n := 13) (by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ])
    have hle : QQ.subgroupOf H0 ≤ CFSG.pCore 3 H0 := le_sSup ⟨hn, hp⟩
    intro x hx
    exact ⟨⟨x, QQ_le_H0 hx⟩, hle (Subgroup.mem_subgroupOf.mpr hx), rfl⟩
  · exact hker' ⟨g, hg⟩ (rhoH0_eq_one_of_comm ⟨g, hg⟩ fun i => hc _ (tbq_mem i))

end CFSG.LeanEval.Ore.M3B
