module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9Defs
public import LeanEval.Ore.Sporadic.M3B.L3B.H1Vanish
public import LeanEval.Ore.Sporadic.M3B.L3B.CentQ
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafH9even

/-!
# `cover_free`: the free Jordan case of the `L3Bres9` cover datum
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

section CoverFreeAux

open CFSG.Monster.B.Pinned

/-- `g³ ∈ ⟨tbw⟩` for `g` of order `9` with `tbw ∈ ⟨g⟩`. -/
theorem cube_mem_zpowers_tbw {g : Gmat} (hbw : tbw ∈ Subgroup.zpowers g) (ho : orderOf g = 9) :
    g ^ 3 ∈ Subgroup.zpowers tbw := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hbw
  have hne : tbw ≠ 1 := by
    intro h1
    have := tbCommData.orderOf_z
    rw [h1, orderOf_one] at this
    omega
  have h3 : g ^ (j * 3) = 1 := by rw [zpow_mul, hj]; exact_mod_cast M3B.tbw_pow_three
  have hd : (9 : ℤ) ∣ j * 3 := by
    have := (orderOf_dvd_iff_zpow_eq_one (x := g) (i := j * 3)).2 h3
    rwa [ho] at this
  obtain ⟨j', rfl⟩ : ∃ j', j = 3 * j' := ⟨j / 3, by omega⟩
  have hj' : ¬ (3 : ℤ) ∣ j' := by
    rintro ⟨q, rfl⟩
    apply hne
    rw [← hj, show 3 * (3 * q) = 9 * q by ring, zpow_mul]
    have : g ^ (9 : ℤ) = 1 := by
      have := pow_orderOf_eq_one g
      rw [ho] at this; exact_mod_cast this
    rw [this, one_zpow]
  refine Subgroup.mem_zpowers_iff.2 ⟨j', ?_⟩
  rw [← hj, ← zpow_mul]
  obtain ⟨q, hq⟩ : ∃ q, j' = 3 * q + 1 ∨ j' = 3 * q + 2 := ⟨j' / 3, by omega⟩
  have h9 : g ^ (9 : ℤ) = 1 := by
    have := pow_orderOf_eq_one g
    rw [ho] at this; exact_mod_cast this
  have key : ∀ t : ℤ, g ^ (9 * t) = 1 := fun t => by rw [zpow_mul, h9, one_zpow]
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 3 * j' * j' = 3 + 9 * t := by
    rcases hq with h | h
    · exact ⟨3 * q ^ 2 + 2 * q, by rw [h]; ring⟩
    · exact ⟨3 * q ^ 2 + 4 * q + 1, by rw [h]; ring⟩
  rw [ht, zpow_add, key, mul_one]
  simp

/-- the `z`-cocycle of `g ∈ H0` lies in `Q`. -/
theorem cocycle_mem_QQ (hker : rhoH0.ker = QQ.subgroupOf H0) (g : H0) :
    zH0⁻¹ * ((g : Gmat)⁻¹ * zH0 * g) ∈ QQ := by
  have hzρ : rhoH0 zBr = -1 := hzρ_bridge
  have h1 : rhoH0 (zBr⁻¹ * (g⁻¹ * zBr * g)) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hzρ]
    have h : (-1 : GL (Fin 12) (ZMod 3))⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
    rw [h]; simp [mul_neg, neg_mul]
  have h2 : (zBr⁻¹ * (g⁻¹ * zBr * g)) ∈ QQ.subgroupOf H0 := by
    rw [← hker]; exact MonoidHom.mem_ker.2 h1
  exact Subgroup.mem_subgroupOf.1 h2

/-- the cocycle of `g ^ k`: coordinates are `b (1 + S + … + S^{k-1})`. -/
theorem cocycle_pow_coord (z g : Gmat) (hgL : g ∈ tbL)
    (hc : z⁻¹ * (g⁻¹ * z * g) ∈ QQ) (k : ℕ) :
    z⁻¹ * ((g ^ k)⁻¹ * z * g ^ k) ∈ QQ ∧
      coord 3 tbq tbw tbM (z⁻¹ * ((g ^ k)⁻¹ * z * g ^ k)) =
        coord 3 tbq tbw tbM (z⁻¹ * (g⁻¹ * z * g)) ᵥ*
          ∑ i ∈ Finset.range k, (CommData.actMat 3 tbq tbw tbM g) ^ i := by
  have hD := tbCommData
  induction k with
  | zero =>
    simp only [pow_zero, inv_one, mul_one, Finset.range_zero, Finset.sum_empty,
      Matrix.vecMul_zero]
    rw [show z⁻¹ * (1 * z) = 1 by group]
    exact ⟨QQ.one_mem, hD.coord_one⟩
  | succ k ih =>
    obtain ⟨ihQ, ihc⟩ := ih
    have hkL : g ^ k ∈ tbL := tbL.pow_mem hgL k
    have hq : (g ^ k)⁻¹ * (z⁻¹ * (g⁻¹ * z * g)) * g ^ k ∈ QQ := tbL_conj (g ^ k) hkL _ hc
    have heq : z⁻¹ * ((g ^ (k + 1))⁻¹ * z * g ^ (k + 1)) =
        (z⁻¹ * ((g ^ k)⁻¹ * z * g ^ k)) * ((g ^ k)⁻¹ * (z⁻¹ * (g⁻¹ * z * g)) * g ^ k) := by
      rw [pow_succ']; group
    rw [heq]
    refine ⟨QQ.mul_mem ihQ hq, ?_⟩
    rw [hD.coord_mul ihQ hq, ihc, h9_coord_conj hkL hc, actMat_pow' hgL k,
      Finset.sum_range_succ, Matrix.vecMul_add]

end CoverFreeAux

/-- (leaf, free case; cohomology) If `ρ g₃` is of free Jordan type `3⁴` the cover datum exists with
`T = -1`: `v (T+1) = 0` is trivial and the condition says that the cocycle `b` lies in
`im (ρ(g₃ g₂) - 1)`.  Proof: `b (1 + S + … + S^{n-1}) = 0` for `S = ρ(g₃g₂)` of order `n = 3·2^k`
(`(g₃g₂)^n ∈ ⟨tbw⟩` is central in `H0`), and `H¹(⟨S⟩, V) = H¹(⟨A⟩, V)^{⟨D⟩} = 0`, as `V` is
`𝔽₃[⟨A⟩]`-free (`A = ρ g₃`; `ker (A-1)² = im (A-1)` by `exists_vecMul_of_free`/rank count) and
`D = ρ g₂` has order prime to `3`.  Alternatively: decompose `b = b₃ + b₂` along `V = V^D ⊕ [D,V]`. -/
theorem cover_free (hker : rhoH0.ker = QQ.subgroupOf H0) (G3 G2 : H0) (hc : G3 * G2 = G2 * G3)
    (hbw : tbw ∈ Subgroup.zpowers (G3 : Gmat)) (ho : orderOf G3 = 9)
    (hb : ∃ b : ℕ, orderOf G2 = 2 ^ b) (hFJ : FreeJordan G3) : CoverDatum (G3 * G2) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨a, ha⟩ := hb
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ a := ⟨_, rfl⟩
  rw [← hm] at ha
  have hD := tbCommData
  have hzH : zH0 ∈ H0 := zH0_mem bridge_holds
  have hG3o : orderOf (G3 : Gmat) = 9 := by rw [← Subgroup.orderOf_coe] at ho; exact ho
  have hcube : (G3 : Gmat) ^ 3 ∈ Subgroup.zpowers tbw := cube_mem_zpowers_tbw hbw hG3o
  have hzp_le : Subgroup.zpowers tbw ≤ QQ := Subgroup.zpowers_le.2 tbw_mem
  have hcm : (G3 : Gmat) * G2 = G2 * G3 := congrArg Subtype.val hc
  -- matrices
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 12) (Fin 12) (ZMod 3),
      A = ((rhoH0 G3 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  obtain ⟨D, hD'⟩ : ∃ D : Matrix (Fin 12) (Fin 12) (ZMod 3),
      D = ((rhoH0 G2 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := ⟨_, rfl⟩
  have hAD : A * D = D * A := by
    have h := congrArg rhoH0 hc
    rw [map_mul, map_mul] at h
    have h2 := congrArg Units.val h
    rw [Units.val_mul, Units.val_mul] at h2
    rw [hA, hD']; exact h2
  have hA3 : A ^ 3 = 1 := by
    have h1 : (G3 ^ 3 : H0) ∈ rhoH0.ker := by
      rw [hker]; exact Subgroup.mem_subgroupOf.2 (hzp_le hcube)
    rw [MonoidHom.mem_ker, map_pow] at h1
    rw [hA, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hDm : D ^ m = 1 := by
    have h1 : rhoH0 (G2 ^ m) = 1 := by rw [← ha, pow_orderOf_eq_one, map_one]
    rw [map_pow] at h1
    rw [hD', ← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hmne : ((m : ℕ) : ZMod 3) ≠ 0 := by
    rw [hm, Nat.cast_pow]
    exact pow_ne_zero a (by decide)
  have hfree : ∀ u : Fin 12 → ZMod 3, u ᵥ* (A - 1) ^ 2 = 0 → ∃ v : Fin 12 → ZMod 3,
      v ᵥ* (A - 1) = u := fun u hu => by
    rw [hA] at hu ⊢
    exact exists_vecMul_of_free _ (by rw [← hA]; exact hA3) hFJ u hu
  obtain ⟨g, hg⟩ : ∃ g : H0, g = G3 * G2 := ⟨_, rfl⟩
  rw [← hg]
  have hgL : (g : Gmat) ∈ tbL := g.2.1
  have hS : ((rhoH0 g : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = A * D := by
    rw [hg, map_mul, Units.val_mul, hA, hD']
  -- the cocycle
  have hcQ := cocycle_mem_QQ hker g
  have hgm : (g : Gmat) ^ (3 * m) ∈ Subgroup.zpowers tbw := by
    have h1 : (g : Gmat) ^ (3 * m) = (G3 : Gmat) ^ (3 * m) * (G2 : Gmat) ^ (3 * m) := by
      rw [hg, Subgroup.coe_mul]; exact (Commute.mul_pow hcm (3 * m))
    have h2 : (G2 : Gmat) ^ (3 * m) = 1 := by
      rw [mul_comm, pow_mul, ← Subgroup.coe_pow, ← ha, pow_orderOf_eq_one]
      simp
    rw [h1, h2, mul_one, pow_mul]
    exact Subgroup.pow_mem _ hcube m
  obtain ⟨hnQ, hnc⟩ := cocycle_pow_coord zH0 (g : Gmat) hgL hcQ (3 * m)
  have hnc0 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM
      (zH0⁻¹ * (((g : Gmat) ^ (3 * m))⁻¹ * zH0 * (g : Gmat) ^ (3 * m))) = 0 := by
    have := h9_comm_zp hzH hgm
    have h2 : ((g : Gmat) ^ (3 * m))⁻¹ * zH0 * (g : Gmat) ^ (3 * m) = zH0 := by
      rw [mul_assoc, this, inv_mul_cancel_left]
    rw [h2, inv_mul_cancel, hD.coord_one]
  have hAct : CFSG.Monster.B.Pinned.CommData.actMat 3 tbq tbw tbM (g : Gmat) = A * D := by
    rw [← hS, rhoH0_apply g hgL, coe_rhoL]
  rw [hnc0, hAct] at hnc
  obtain ⟨v, hv⟩ := h1_vanish_mat A D hAD hA3 m hmne hDm hfree _ hnc.symm
  refine ⟨-1, ⟨zBr, hzρ_bridge⟩, by simp, neg_one_ne_one_GL, by rw [mfix_neg_one]; norm_num,
    by simp, v, by simp, ?_⟩
  rw [hS]
  have h2 : (((-1 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> decide
  rw [h2, Matrix.vecMul_one, hv]

end CFSG.LeanEval.Ore.M
