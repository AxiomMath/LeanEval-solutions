module

public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9Chk0
public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9Chk1
public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9Chk2

/-!
# L3B piece 3b (i): `P̄` has exponent dividing `9`, hence so do the 3-elements of `ρ(H0)`

`pow9_ok` is a kernel check on the 2187 packed elements of `P̄` (`x^9 = ((x²)²)² x`); then
`three_elem_pow9`: if `R ≤ GL₁₂(𝔽₃)` contains `gen1, gen2, gen3` and has `3`-part `3^7`, every
3-element of `R` has `a^9 = 1` (Sylow conjugacy to `P̄`).
-/

@[expose] public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.N3

/-- Kernel check: all 2187 elements of `P̄` (packed as `elt n`) satisfy `x^9 = 1`. -/
theorem pow9_ok : ∀ n < 2187, pow9C (elt n) = cId := by
  intro n hn
  by_cases h0 : n < 729
  · simpa using pow9_ok_0 n h0
  · by_cases h1 : n < 1458
    · have := pow9_ok_1 (n - 729) (by omega)
      rwa [show 729 + (n - 729) = n by omega] at this
    · have := pow9_ok_2 (n - 1458) (by omega)
      rwa [show 1458 + (n - 1458) = n by omega] at this

/-- `cMat` (packing of a matrix into a natural number) intertwines squaring with the packed `sqC`. -/
theorem cMat_sq (x : GLt) : cMat ((x ^ 2 : GLt) : Mat) = sqC (cMat (x : Mat)) := by
  rw [pow_two, Units.val_mul, cMat_mul]; rfl

/-- `cMat` intertwines the 9th power with the packed `pow9C` (`x⁹ = ((x²)²)² x`). -/
theorem cMat_pow9 (x : GLt) : cMat ((x ^ 9 : GLt) : Mat) = pow9C (cMat (x : Mat)) := by
  have e : x ^ 9 = ((x ^ 2) ^ 2) ^ 2 * x := by rw [← pow_mul, ← pow_mul, ← pow_succ]
  rw [e, Units.val_mul, cMat_mul, cMat_sq, cMat_sq, cMat_sq]
  rfl

/-- Every element of the Sylow 3-subgroup `P̄` of `ρ(H0)` has `x^9 = 1`. -/
theorem Pbar_pow9 (x : GLt) (hx : x ∈ Pbar) : x ^ 9 = 1 := by
  obtain ⟨n, hn, hxn⟩ := mem_elt_of_mem x hx
  apply Units.ext; apply cMat_inj
  rw [cMat_pow9, hxn, pow9_ok n hn, Units.val_one, cId_ok]

/-- Every `3`-element of a subgroup `R ≤ GL₁₂(𝔽₃)` that contains `gen1, gen2, gen3` and has `3`-part
`3^7` satisfies `a^9 = 1` (Sylow conjugacy to `P̄`). -/
theorem three_elem_pow9 (R : Subgroup GLt) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (hR : (Nat.card R).factorization 3 = 7) (a : GLt) (ha : a ∈ R) (k : ℕ)
    (hk : orderOf a = 3 ^ k) : a ^ 9 = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hPR : Pbar ≤ R := by
    apply (Subgroup.closure_le R).2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact Wg_mem R h1 h2 h3 _
  let P1 : Subgroup R := Pbar.subgroupOf R
  have hP1card : Nat.card P1 = 3 ^ (Nat.card R).factorization 3 := by
    rw [hR, show Nat.card P1 = Nat.card Pbar from
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPR).toEquiv, card_Pbar]
    norm_num
  let S1 : Sylow 3 R := Sylow.ofCard P1 hP1card
  have hS1 : (S1 : Subgroup R) = P1 := Sylow.coe_ofCard P1 hP1card
  let a' : R := ⟨a, ha⟩
  have ha'o : orderOf a' = 3 ^ k := by rw [← hk]; exact Subgroup.orderOf_mk a ha
  have hpg : IsPGroup 3 (Subgroup.zpowers a') :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, ha'o])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq R S1 Q
  have haQ : a' ∈ (Q : Subgroup R) := hQ (Subgroup.mem_zpowers a')
  have : a' ∈ ((g • S1 : Sylow 3 R) : Subgroup R) := by rw [hg]; exact haQ
  have hmem := (mem_smul_sylow S1 g a').1 this
  rw [hS1] at hmem
  have hP : ((g⁻¹ * a' * g : R) : GLt) ∈ Pbar := Subgroup.mem_subgroupOf.1 hmem
  have h9 := Pbar_pow9 _ hP
  have : (g⁻¹ * a' * g) ^ 9 = 1 := Subtype.ext (by simpa using h9)
  have e : (g⁻¹ * a' * g) ^ 9 = g⁻¹ * a' ^ 9 * g := by
    have := (conj_pow (a := g⁻¹) (b := a') (i := 9))
    simpa using this
  rw [e] at this
  have h' : a' ^ 9 = 1 := by
    have h2 : a' ^ 9 = g * (g⁻¹ * a' ^ 9 * g) * g⁻¹ := by group
    rw [h2, this]; group
  have := congrArg Subtype.val h'
  simpa using this

end CFSG.LeanEval.Ore.M3B.N3
