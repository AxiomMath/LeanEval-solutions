module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9Defs
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9Free
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF1
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF2
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Main
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF3
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.Glue
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.MA
public import LeanEval.Ore.Sporadic.M3B.L3B.Split.MB

/-!
# `cover_nonfree`: glue from the pair datum `(A, D)`

`cover_nonfree_glue` derives `CoverDatum (G3 * G2)` in the non-free, residual case from

* `pair_cover_data` (finite data, matrices only): for commuting `A, D ∈ ρ(H0)`, `A³ = 1`
  non-free, `D` a `2`-element with `D = 1` or `mfix (D^{2^{e-1}}) = 8`, and cocycles `b₃` (of `G3`),
  `b₂` (of `G2`) compatible with `G3 G2 = G2 G3`: either the cover datum holds for
  `b = b₂ + b₃ D`, or `(A-1)² = 0` and `q(b₃) = 0`;
* `exists_cube_one_lift` (splitting `Ã³ = 1`) + the cube formula `cube_eq_one_of_q_zero`,
  which excludes the second alternative since `G3` has order `9`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

open CFSG.Monster.B.Pinned

/-- (data leaf; `BLUEPRINT-H9even.md` §6) The pair cover for a non-free order-`3` element `A` and a
commuting `2`-element `D` of `ρ(H0)` which is `1` or whose involution `D^{2^{e-1}}` has `mfix = 8`
(rank `4`).  `b₃`, `b₂` are the `z`-cocycles of the `3`- and `2`-part, `b = b₃ D + b₂` is the
cocycle of `G3 G2`.  Either a cover `T` exists for `b`, or `A` has type `(6,0)` (or `A = 1`) and the
quadratic form `q(b₃)` vanishes (GAP: all uncovered classes have `q = 0`, `h9q.g`). -/
theorem pair_cover_data (A D : GL (Fin 12) (ZMod 3)) (hA : A ∈ rhoH0.range)
    (hD : D ∈ rhoH0.range) (hAD : A * D = D * A) (hA3 : A ^ 3 = 1)
    (hr : Matrix.rank (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) ^ 2) ≠ 4)
    (e : ℕ) (hDe : D ^ 2 ^ e = 1) (hres : D = 1 ∨ mfix (D ^ 2 ^ (e - 1)) = 8)
    (b3 b2 : Fin 12 → ZMod 3)
    (h3 : b3 ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0)
    (h2 : b2 ᵥ* ∑ i ∈ Finset.range (2 ^ e), (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ i = 0)
    (hc : b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + b2 =
      b3 + b2 ᵥ* (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) :
    (∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧
      T * (A * D) = (A * D) * T ∧
      ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
        (b2 + b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3))) ᵥ*
          ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
        v ᵥ* (((A * D : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)) ∨
    (((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)
        = 0 ∧ cubeQ (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) b3 = 0) := by
  exact pair_cover_data_main A D e b3 b2 ⟨hA, hD, hAD, hA3, hr, hDe, hres, h3, h2, hc⟩

/-- (splitting) an element `g ∈ H0` with `(ρ g - 1)² = 0` has a lift `a` commuting with
`zH0` and with `a³ = 1`. -/
theorem exists_cube_one_lift (hker : rhoH0.ker = QQ.subgroupOf H0) (g : H0)
    (hN : ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
      ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 0) :
    ∃ a : H0, rhoH0 a = rhoH0 g ∧ (a : Gmat) * zH0 = zH0 * (a : Gmat) ∧ (a : Gmat) ^ 3 = 1 := by
  by_cases h1 : rhoH0 g = 1
  · exact ⟨1, by rw [map_one, h1], by simp, by simp⟩
  · obtain ⟨h, hρ, hz, h3⟩ := CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.exists_split
      CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.agreeA
      CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.agreeB
    -- the two copies of the word `R0w` (`Split.Glue` and `Split.ClassData`) are the same literal
    have e : CFSG.Applications.LeanEval.Ore.Sporadic.M3B.Split.R0w =
        CFSG.LeanEval.Ore.M3B.N3.R0w := rfl
    rw [e] at hρ
    exact exists_lift_cube_one hker ⟨h, hρ, hz, h3⟩ g hN h1

/-- product formula for the `z`-cocycle: `c(xy) = c(y) + c(x) ρ(y)`. -/
theorem cocycle_mul_coord (hker : rhoH0.ker = QQ.subgroupOf H0) (x y : H0) :
    coord 3 tbq tbw tbM (zH0⁻¹ * (((x * y : H0) : Gmat)⁻¹ * zH0 * ((x * y : H0) : Gmat))) =
      coord 3 tbq tbw tbM (zH0⁻¹ * ((y : Gmat)⁻¹ * zH0 * (y : Gmat))) +
      coord 3 tbq tbw tbM (zH0⁻¹ * ((x : Gmat)⁻¹ * zH0 * (x : Gmat))) ᵥ*
        (rhoH0 y : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  have hD := tbCommData
  have hxQ := cocycle_mem_QQ hker x
  have hyQ := cocycle_mem_QQ hker y
  have hq : (y : Gmat)⁻¹ * (zH0⁻¹ * ((x : Gmat)⁻¹ * zH0 * x)) * y ∈ QQ :=
    tbL_conj (y : Gmat) y.2.1 _ hxQ
  have heq : zH0⁻¹ * (((x * y : H0) : Gmat)⁻¹ * zH0 * ((x * y : H0) : Gmat)) =
      (zH0⁻¹ * ((y : Gmat)⁻¹ * zH0 * y)) *
        ((y : Gmat)⁻¹ * (zH0⁻¹ * ((x : Gmat)⁻¹ * zH0 * x)) * y) := by
    simp only [Subgroup.coe_mul]; group
  rw [heq, hD.coord_mul hyQ hq, h9_coord_conj y.2.1 hxQ, actMat_eq_rhoH0]

set_option maxHeartbeats 800000 in
/-- **`cover_nonfree`** (modulo `pair_cover_data`, `exists_cube_one_lift`). -/
theorem cover_nonfree_glue (hker : rhoH0.ker = QQ.subgroupOf H0) (G3 G2 : H0)
    (hc : G3 * G2 = G2 * G3) (hbw : tbw ∈ Subgroup.zpowers (G3 : Gmat)) (ho : orderOf G3 = 9)
    (hb : ∃ b : ℕ, orderOf G2 = 2 ^ b) (hFJ : ¬ FreeJordan G3)
    (hres : ¬ TwoPartDirect G2) : CoverDatum (G3 * G2) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have hzH : zH0 ∈ H0 := zH0_mem bridge_holds
  obtain ⟨e, he⟩ := hb
  have hG3o : orderOf (G3 : Gmat) = 9 := by rw [← Subgroup.orderOf_coe] at ho; exact ho
  have hcube : (G3 : Gmat) ^ 3 ∈ Subgroup.zpowers tbw := cube_mem_zpowers_tbw hbw hG3o
  have hzp_le : Subgroup.zpowers tbw ≤ QQ := Subgroup.zpowers_le.2 tbw_mem
  have hcg := cocycle_mul_coord hker G3 G2
  -- notation
  set A : GL (Fin 12) (ZMod 3) := rhoH0 G3 with hAdef
  set D : GL (Fin 12) (ZMod 3) := rhoH0 G2 with hDdef
  have hAD : A * D = D * A := by rw [hAdef, hDdef, ← map_mul, ← map_mul, hc]
  have hA3 : A ^ 3 = 1 := by
    have h1 : (G3 ^ 3 : H0) ∈ rhoH0.ker := by
      rw [hker]; exact Subgroup.mem_subgroupOf.2 (hzp_le hcube)
    rw [MonoidHom.mem_ker, map_pow] at h1
    exact h1
  have hG2e : G2 ^ 2 ^ e = 1 := by rw [← he]; exact pow_orderOf_eq_one G2
  have hDe : D ^ 2 ^ e = 1 := by rw [hDdef, ← map_pow, hG2e, map_one]
  have hres' : D = 1 ∨ mfix (D ^ 2 ^ (e - 1)) = 8 := by
    by_cases h1 : G2 = 1
    · left; rw [hDdef, h1, map_one]
    · right
      by_contra hne
      apply hres
      refine ⟨h1, e, he, ?_⟩
      rw [map_pow]; exact hne
  -- cocycles
  set b3 := coord 3 tbq tbw tbM (zH0⁻¹ * ((G3 : Gmat)⁻¹ * zH0 * (G3 : Gmat))) with hb3
  set b2 := coord 3 tbq tbw tbM (zH0⁻¹ * ((G2 : Gmat)⁻¹ * zH0 * (G2 : Gmat))) with hb2
  have hAm : CommData.actMat 3 tbq tbw tbM (G3 : Gmat) =
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) := actMat_eq_rhoH0 G3
  have hDm : CommData.actMat 3 tbq tbw tbM (G2 : Gmat) =
      (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) := actMat_eq_rhoH0 G2
  have h3 : b3 ᵥ* (1 + (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) +
      (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ 2) = 0 := by
    obtain ⟨-, hnc⟩ := cocycle_pow_coord zH0 (G3 : Gmat) G3.2.1 (cocycle_mem_QQ hker G3) 3
    rw [hAm] at hnc
    have h0 : coord 3 tbq tbw tbM
        (zH0⁻¹ * (((G3 : Gmat) ^ 3)⁻¹ * zH0 * (G3 : Gmat) ^ 3)) = 0 := by
      have := h9_comm_zp hzH hcube
      rw [show ((G3 : Gmat) ^ 3)⁻¹ * zH0 * (G3 : Gmat) ^ 3 = zH0 by
        rw [mul_assoc, this, inv_mul_cancel_left], inv_mul_cancel, hD.coord_one]
    rw [h0] at hnc
    simpa [Finset.sum_range_succ, add_assoc] using hnc.symm
  have h2 : b2 ᵥ* ∑ i ∈ Finset.range (2 ^ e), (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) ^ i = 0 := by
    obtain ⟨-, hnc⟩ := cocycle_pow_coord zH0 (G2 : Gmat) G2.2.1 (cocycle_mem_QQ hker G2) (2 ^ e)
    rw [hDm] at hnc
    have hg1 : (G2 : Gmat) ^ 2 ^ e = 1 := by
      rw [← Subgroup.coe_pow, hG2e]; rfl
    rw [hg1] at hnc
    simp only [inv_one, mul_one, one_mul, inv_mul_cancel, hD.coord_one] at hnc
    exact hnc.symm
  have hcc : b3 ᵥ* (D : Matrix (Fin 12) (Fin 12) (ZMod 3)) + b2 =
      b3 + b2 ᵥ* (A : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
    have h := congrArg (fun x : H0 => coord 3 tbq tbw tbM
      (zH0⁻¹ * ((x : Gmat)⁻¹ * zH0 * (x : Gmat)))) hc
    simp only [cocycle_mul_coord hker] at h
    exact (add_comm _ _).trans h
  rcases pair_cover_data A D ⟨G3, rfl⟩ ⟨G2, rfl⟩ hAD hA3 hFJ e hDe hres' b3 b2 h3 h2 hcc with
    ⟨T, hT, hT2, hT1, hTm, hTc, v, hv1, hv2⟩ | ⟨hN, hq⟩
  · refine ⟨T, hT, hT2, hT1, hTm, ?_, v, hv1, ?_⟩
    · rw [map_mul]; exact hTc
    · rw [hcg, map_mul]; exact hv2
  · exfalso
    obtain ⟨a, hρ, hac, ha3⟩ := exists_cube_one_lift hker G3 hN
    have h1 := cube_eq_one_of_q_zero hker G3 a hρ hac hN ha3 hq
    have h2 : orderOf G3 ∣ 3 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using h1))
    rw [ho] at h2
    omega

end CFSG.LeanEval.Ore.M
