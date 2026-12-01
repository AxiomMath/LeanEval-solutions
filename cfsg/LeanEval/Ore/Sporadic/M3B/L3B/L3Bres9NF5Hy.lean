module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyP3
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyGrp

/-!
# `pair_cover_data`, leaf H: `y1` and the `C(y1)`-class representatives of `A`

* `y1_props` (`L3Bres9NF5HyY`): `y1 ∈ ρ(H0)`, `y1² = 1`, `mfix y1 = 8`.
* `exists_conj_Hrep`: an order-`3` element of `H = C_{ρ(H0)}(y1)` is `H`-conjugate to some `repA k`.
  Proof: `|H| = 2^14·3^4·5` (`L3Bres9NF5HyOrb`), so the explicit subgroup `P3 = ⟨sg i⟩` of order `81`
  is a Sylow `3`-subgroup of `H`; every element of `P3` of order `3` is conjugated to a `repA k` by an
  explicit word in `H` (`L3Bres9NF5HyChkT`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg Wc mm cMat cId cMat_Wg cMat_mul cMat_inj cId_ok Wg_mem)

local notation "Mat" => Matrix (Fin 12) (Fin 12) (ZMod 3)
local notation "GL12" => GL (Fin 12) (ZMod 3)

/-- every element of order `3` of `P3` is conjugated to some `repA k` by an element of `H`. -/
theorem conj_table (x : GL12) (hx : x ∈ P3) (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1) :
    ∃ c ∈ rhoH0.range, c * y1 = y1 * c ∧ ∃ k < 4, c * x = repA k * c := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  have h1 : gen1 ∈ rhoH0.range := hgens _ (by simp)
  have h2 : gen2 ∈ rhoH0.range := hgens _ (by simp)
  have h3 : gen3 ∈ rhoH0.range := hgens _ (by simp)
  obtain ⟨n, hn, hxn⟩ := mem_elt_of_mem_P3 x hx
  have hne : tList.getD n 0 ≠ cId := by
    intro h
    apply hx1
    apply Units.ext
    apply cMat_inj
    rw [hxn, h, Units.val_one, cId_ok]
  have h3c : mm (mm (tList.getD n 0) (tList.getD n 0)) (tList.getD n 0) = cId := by
    have := congrArg (fun u : GL12 => cMat (u : Mat)) hx3
    simp only [pow_succ, pow_zero, one_mul, Units.val_mul, cMat_mul, hxn, Units.val_one, cId_ok]
      at this
    exact this
  obtain ⟨t, ht, rfl⟩ := tab_cover n hn hne h3c
  obtain ⟨-, hk, hw, hcode⟩ := tab_ok t ht
  refine ⟨Hg t.2.2, Hg_mem _ h1 h2 h3 _, Hg_comm _ hw, t.2.1, hk, ?_⟩
  apply Units.ext
  apply cMat_inj
  rw [Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, cMat_Hg _ hw, cMat_repA _ hk, hxn]
  exact hcode

/-- Sylow reduction in `H`: an element of `H` of order `3` is `H`-conjugate into `P3`. -/
theorem exists_conj_P3 (a : GL12) (ha : a ∈ Hy) (ha3 : a ^ 3 = 1) (ha1 : a ≠ 1) :
    ∃ C ∈ Hy, C⁻¹ * a * C ∈ P3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact exists_conj_mem_of_card_eq P3_le_Hy
    (by rw [card_Hy_factorization, card_P3]; norm_num) ha ha3 ha1

/-- (data leaf H; `BLUEPRINT-H9even.md` §7.4) **`C(y1)`-classification of order-`3` elements.**
`H = C_{ρ(H0)}(y1)` has order `2^14·3^4·5` (`card_cent_rho_uH0_le`, GAP: equality), a Sylow
`3`-subgroup `P3` of order `81` (`S3gens` in `tools/m3b_h9/d4.out`), whose `12` classes of elements
of order `3` fuse in `H` to `4` classes `repA 0..3`; hence every `A ∈ H` of order `3`, `A ≠ 1`
is `H`-conjugate to some `repA k`. -/
theorem exists_conj_Hrep (A : GL (Fin 12) (ZMod 3)) (hA : A ∈ rhoH0.range) (hA3 : A ^ 3 = 1)
    (hA1 : A ≠ 1) (hy : A * y1 = y1 * A) :
    ∃ c ∈ rhoH0.range, c * y1 = y1 * c ∧ ∃ k < 4, c * A * c⁻¹ = repA k := by
  obtain ⟨C, hC, hCP⟩ := exists_conj_P3 A (mem_Hy.2 ⟨hy.symm, hA⟩) hA3 hA1
  have hC' := mem_Hy.1 hC
  obtain ⟨c, hc, hcy, k, hk, hcx⟩ :=
    conj_table _ hCP (conj_pow_three_eq_one C hA3) (conj_ne_one C hA1)
  exact ⟨c * C⁻¹, rhoH0.range.mul_mem hc (rhoH0.range.inv_mem hC'.2),
    mul_inv_comm_of_comm hcy hC'.1, k, hk, conj_mul_inv_eq hcx⟩

end CFSG.LeanEval.Ore.M
