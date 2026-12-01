module

public import LeanEval.Ore.Sporadic.M3B.L3B.Assemble
public import LeanEval.Ore.Sporadic.M3B.L3B.Order81
public import LeanEval.Ore.Sporadic.M3B.Conj
public import LeanEval.Ore.Sporadic.M3B.ConjW
public import LeanEval.Ore.Sporadic.M3B.FixData
public import LeanEval.Ore.Sporadic.M3B.ConjA
public import LeanEval.Ore.Sporadic.M3B.ConjMfix
public import LeanEval.Ore.Sporadic.MLoc.FiveAUnique
public import LeanEval.Ore.Sporadic.M3B.Normal3.Main

/-!
# L3B piece 4: `CgL3B` from the external inputs

`cgL3B_final` wires `cgL3B_of_core`, `l3bcore_of`, `h81_of` and `twoB_of_mfix` with the real P12
elements `zH0`, `wH0` (`M3B/Conj`, `M3B/ConjW`).  The remaining hypotheses, with their owners:

| hypothesis | content | owner |
|---|---|---|
| `hB : Bridge` | corpus generators = native words | WordBridge (ff3ac25c) |
| `hC` | `C(tbw) = H0` | P18 (`centralizer_tbw_eq_H0`) |
| `hker` | `ker ρ = Q ∩ H0` | P11 |
| `hcard` | `\|ρ(H0)\| = 2 \|Suz\|` | P9 (08b00363) |
| `hcls` | classes of involutions of `ρ(H0)` (`mfix` 0, 4 / `wH0`, 8) | P9 (08b00363) |
| `hcls5` | `mfix` of order-5 elements of `ρ(H0)` | 08b00363 |
| `h2A` | `uH0` is a 2A involution (`\|C(uH0)\| = 2 \|B\|`) | 0f508134 |
| `h0 h7 h11 h13 … h47` | `CgL0 CgL7 CgL11 CgLp p S` | c5111ca2 / 0879c10c |
| `hres : L3Bres` | the residual (3-part of order 9, or 27 with 2-part ≥ 4) | 090e7aa4 |
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B

/-- If the action matrix of `g ∈ H0` on `Q/Z` is `-1`, then `rhoH0 g = -1`. -/
theorem rhoH0_neg_one {g : H0}
    (h : CFSG.Monster.B.Pinned.CommData.actMat 3 tbq tbw tbM (g : Gmat) = -1) :
    rhoH0 g = -1 := by
  apply Units.ext
  rw [Units.val_neg, Units.val_one, ← h, rhoH0_apply g g.2.1, coe_rhoL]

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **L3B, final.** -/
theorem cgL3B_final (hB : Bridge) (hC : Subgroup.centralizer ({tbw} : Set Gmat) = H0)
    (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (hcls : ∀ A ∈ rhoH0.range, orderOf A = 2 →
      (mfix A = 0 ∧ A = -1) ∨
        (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 ⟨wH0, wH0_mem hB⟩ * h⁻¹) ∨
        mfix A = 8)
    (hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 ⟨aH0, (aH0_mem hB : aH0 ∈ H0)⟩ * h⁻¹))
    (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder)
    (h0 : CgL0) (h7 : CgL7) (h11 : CgL11) (h13 : CgLp 13 {13, 26, 104})
    (h17 : CgLp 17 {17, 34}) (h19 : CgLp 19 {19, 38}) (h23 : CgLp 23 ∅)
    (h31 : CgLp 31 {31, 62}) (h47 : CgLp 47 {47, 94}) (hres : L3Bres) : CgL3B := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set z' : H0 := ⟨zH0, zH0_mem hB⟩ with hz'
  set w' : H0 := ⟨wH0, wH0_mem hB⟩ with hw'
  have hzρ : rhoH0 z' = -1 := rhoH0_neg_one (actMat_zH0 hB)
  have hz2 : orderOf z' = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext; show zH0 ^ 2 = 1; rw [pow_two]; exact zH0_sq
    · intro h1
      rw [h1, map_one] at hzρ
      exact neg_one_ne_one_GL hzρ.symm
  have hw2 : orderOf w' = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext; show wH0 ^ 2 = 1; rw [pow_two]; exact wH0_sq
    · intro h1
      have h2 : wH0 = 1 := by
        have : (w' : Gmat) = 1 := by rw [h1]; rfl
        exact this
      have := actMat_wH0 hB
      rw [h2, tbCommData.actMat_one] at this
      have h3 : (wMat : Matrix (Fin 12) (Fin 12) (ZMod 3)) ≠ 1 := by decide +kernel
      exact h3 this.symm
  have hzx : IsConj xGmat (z' : Gmat) := isConj_iff.2 ⟨hzH0⁻¹, by
    show hzH0⁻¹ * xGmat * hzH0⁻¹⁻¹ = zH0
    rw [inv_inv]
    calc hzH0⁻¹ * xGmat * hzH0 = hzH0⁻¹ * (xGmat * hzH0) := by group
      _ = hzH0⁻¹ * (hzH0 * zH0) := by rw [zH0_conj]
      _ = zH0 := by group⟩
  have hwx : IsConj xGmat (w' : Gmat) := isConj_iff.2 ⟨(gw hwN)⁻¹, by
    show (gw hwN)⁻¹ * xGmat * (gw hwN)⁻¹⁻¹ = wH0
    rw [inv_inv]
    calc (gw hwN)⁻¹ * xGmat * gw hwN = (gw hwN)⁻¹ * (xGmat * gw hwN) := by group
      _ = (gw hwN)⁻¹ * (gw hwN * wH0) := by rw [wH0_conj]
      _ = wH0 := by group⟩
  have h2B := twoB_of_mfix z' w' hz2 hw2 hzρ hker hcls hzx hwx
  have h5A : Is5A aH0 := ⟨orderOf_aH0 hB, aH0_invertedByTwoA hB h2A⟩
  have haA : IsConj t5A aH0 := is5A_conj ⟨aH0, h5A⟩ h5A
  have hcard3 : (Nat.card rhoH0.range).factorization 3 = 7 := by
    rw [hcard]; exact N3.factorization_three
  have h81 := h81_of hker hcard3
  let I : L3BIn :=
    { hker := hker, h2B := h2B, zH0 := z', hz2 := hz2, hzρ := hzρ,
      aH0 := ⟨aH0, (aH0_mem hB : aH0 ∈ H0)⟩,
      haA := haA,
      haH := by
        show orderOf (⟨aH0, (aH0_mem hB : aH0 ∈ H0)⟩ : H0) = 5
        exact (Subgroup.orderOf_mk (H := H0) aH0 (aH0_mem hB : aH0 ∈ H0)).trans (orderOf_aH0 hB),
      hcls5 := hcls5, h0 := h0, h7 := h7, h11 := h11, h13 := h13, h17 := h17,
      h19 := h19, h23 := h23, h31 := h31, h47 := h47 }
  exact cgL3B_of_core hC (l3bcore_of I h81 hres)

end CFSG.LeanEval.Ore.M
