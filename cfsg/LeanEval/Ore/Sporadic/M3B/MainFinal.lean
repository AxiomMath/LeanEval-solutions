module

public import LeanEval.Ore.Sporadic.M3B.Main
public import LeanEval.Ore.Sporadic.M3B.Core
public import LeanEval.Ore.Sporadic.M3B.StepTM
public import LeanEval.Ore.Sporadic.M3B.FixZW
public import LeanEval.Ore.Sporadic.M3B.Conj
public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.FixData
public import LeanEval.Ore.Sporadic.M3B.Normal3.Main

/-!
# M-3B: `C_M(tbw) = H0` from the external leaf hypotheses

`centralizer_tbw_eq_H0_final` wires P18 (`Main.lean`) with Step T (`stepT_index`, using
`fixUnique_inv` for the real `zH0`, `wH0`), and derives `|H0| = 3¹³·2·|Suz|` from `ker ρ = Q` and
`|ρ(H0)| = 2|Suz|`.  Corollaries: the order of `C(tbw)`, `C(tbw) ≤ N(Q)`, and `H3B_core` with
`hNormal3` discharged.

Leaf hypotheses (owners):
* `hB : Bridge` (WordBridge);
* `hker : ker ρ = Q ∩ H0` (P11, ff3ac25c);
* `hcard : |ρ(H0)| = 2|Suz|`, `hcls` (P9, 08b00363);
* `hFz`, `hFw` (P13 → P14, fd30d223);
* `h5`, `h11` (P16, P17).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

/-- `|H0| = |ker ρ| · |ρ(H0)|` -/
theorem card_H0_of (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600) :
    Nat.card H0 = 3 ^ 13 * 2 * suzOrd := by
  have h := Subgroup.card_ker_mul_card_range rhoH0
  have hk : Nat.card rhoH0.ker = 3 ^ 13 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ]
  rw [hk, hcard] at h
  rw [← h]; norm_num [suzOrd]

theorem rhoH0_zH0_neg (hB : Bridge) : rhoH0 ⟨zH0, zH0_mem hB⟩ = -1 := by
  apply Units.ext
  have h := actMat_zH0 hB
  rw [Units.val_neg, Units.val_one, ← h]
  exact coe_rhoL ⟨zH0, (zH0_mem hB).1⟩

theorem zH0_order (hB : Bridge) : orderOf (⟨zH0, zH0_mem hB⟩ : H0) = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext; show zH0 ^ 2 = 1; rw [pow_two]; exact zH0_sq
  · intro h1
    have := rhoH0_zH0_neg hB
    rw [h1, map_one] at this
    exact neg_one_ne_one_GL this.symm

theorem wH0_order (hB : Bridge) : orderOf (⟨wH0, wH0_mem hB⟩ : H0) = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext; show wH0 ^ 2 = 1; rw [pow_two]; exact wH0_sq
  · intro h1
    have h2 : wH0 = 1 := by
      have : ((⟨wH0, wH0_mem hB⟩ : H0) : Gmat) = 1 := by rw [h1]; rfl
      exact this
    have := actMat_wH0 hB
    rw [h2, tbCommData.actMat_one] at this
    have h3 : (wMat : Matrix (Fin 12) (Fin 12) (ZMod 3)) ≠ 1 := by decide +kernel
    exact h3 this.symm

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- **M-3B main theorem:** `C_M(tbw) = H0`. -/
theorem centralizer_tbw_eq_H0_final (hB : Bridge) (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (hcls : ∀ A ∈ rhoH0.range, orderOf A = 2 →
      (mfix A = 0 ∧ A = -1) ∨
        (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 ⟨wH0, wH0_mem hB⟩ * h⁻¹) ∨
        mfix A = 8)
    (hFz : FixUniqueIn H0 (Subgroup.centralizer {tbw}) zH0)
    (hFw : FixUniqueIn H0 (Subgroup.centralizer {tbw}) wH0)
    (h5 : 5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h11 : 11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1) :
    Subgroup.centralizer ({tbw} : Set Gmat) = H0 := by
  have hcardH := card_H0_of hker hcard
  have h2pow : 2 ^ 14 ∣ Nat.card H0 := by rw [hcardH]; norm_num [suzOrd]
  have htype := fixUnique_inv ⟨zH0, zH0_mem hB⟩ ⟨wH0, wH0_mem hB⟩ (zH0_order hB) (wH0_order hB)
    (rhoH0_zH0_neg hB) hker hFz hFw hcls
  have h2 := stepT_index hker h2pow htype
  exact centralizer_tbw_eq_H0 hcardH h2 h5 h11

/-- the hypotheses of `centralizer_tbw_eq_H0_final`, bundled -/
structure MainIn (hB : Bridge) : Prop where
  hker : rhoH0.ker = QQ.subgroupOf H0
  hcard : Nat.card rhoH0.range = 2 * 448345497600
  hcls : ∀ A ∈ rhoH0.range, orderOf A = 2 →
    (mfix A = 0 ∧ A = -1) ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 ⟨wH0, wH0_mem hB⟩ * h⁻¹) ∨
      mfix A = 8
  hFz : FixUniqueIn H0 (Subgroup.centralizer {tbw}) zH0
  hFw : FixUniqueIn H0 (Subgroup.centralizer {tbw}) wH0
  h5 : 5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1
  h11 : 11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
theorem MainIn.h2 {hB : Bridge} (I : MainIn hB) :
    2 ^ 9 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 := by
  have hcardH := card_H0_of I.hker I.hcard
  have h2pow : 2 ^ 14 ∣ Nat.card H0 := by rw [hcardH]; norm_num [suzOrd]
  exact stepT_index I.hker h2pow (fixUnique_inv ⟨zH0, zH0_mem hB⟩ ⟨wH0, wH0_mem hB⟩ (zH0_order hB)
    (wH0_order hB) (rhoH0_zH0_neg hB) I.hker I.hFz I.hFw I.hcls)

theorem MainIn.eq {hB : Bridge} (I : MainIn hB) : Subgroup.centralizer ({tbw} : Set Gmat) = H0 :=
  centralizer_tbw_eq_H0_final hB I.hker I.hcard I.hcls I.hFz I.hFw I.h5 I.h11

/-- `|C_M(tbw)| = 3¹³ · 2 · |Suz|` -/
theorem card_centralizer_tbw_final {hB : Bridge} (I : MainIn hB) :
    Nat.card (Subgroup.centralizer {tbw}) = 3 ^ 13 * 2 * suzOrd := by
  rw [I.eq, card_H0_of I.hker I.hcard]

/-- `C_M(tbw) ≤ N_M(Q)` -/
theorem centralizer_tbw_le_normalizer_final {hB : Bridge} (I : MainIn hB) :
    Subgroup.centralizer {tbw} ≤ Subgroup.normalizer (QQ : Set Gmat) :=
  centralizer_tbw_le_normalizer (card_H0_of I.hker I.hcard) I.h2 I.h5 I.h11

/-- `H3B_core` with `hNormal3` discharged: `Q` is the 3-core of `C(tbw)` and self-centralising. -/
theorem H3B_core_final {hB : Bridge} (I : MainIn hB) :
    (CFSG.pCore 3 (Subgroup.centralizer ({tbw} : Set Gmat))).map (Subgroup.subtype _) = QQ ∧
      ∀ g ∈ Subgroup.centralizer ({tbw} : Set Gmat), (∀ r ∈ QQ, g * r = r * g) → g ∈ QQ := by
  refine H3B_core I.eq I.hker ?_
  intro N hN hneg
  haveI := hN
  exact N3.hNormal3 rhoH0.range (gen_mem_range _ (by simp)) (gen_mem_range _ (by simp))
    (gen_mem_range _ (by simp)) I.hcard N hneg

end CFSG.LeanEval.Ore.M3B
