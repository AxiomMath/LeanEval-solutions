module

public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9
public import LeanEval.Ore.Sporadic.M3B.L3B.Res27Chk1
public import LeanEval.Ore.Sporadic.M3B.L3B.Res27Chk2

/-!
# `L3B` order `27`: a `2`-element commuting with an order-`9` element of `ρ(H0)` has order `≤ 2`

`two_elem_sq_of_order9`: if `R ≤ GL₁₂(𝔽₃)` contains `gen1, gen2, gen3` and has `3`-part `3^7`, `a ∈ R`
with `a⁹ = 1 ≠ a³` and `y` of `2`-power order commutes with `a`, then `y² = 1`.  Proof: `a` is
`R`-conjugate into the Sylow subgroup `P̄`; by the kernel check (`Res27Chk*`) every order-`9` element of
`P̄` is `GL`-conjugate to the Jordan matrix `J0` of type `(8, 4)`, whose commutant has no element of
order `4` (`sq_eq_one_of_comm`).
-/

public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.L27

open CFSG.LeanEval.Ore.M3B.N3 CFSG.LeanEval.Ore.M3B

/-- Kernel check: each of the 2187 elements `x` of `P̄` has `x³ = 1` or is `GL`-conjugate to the Jordan
matrix `J0` of type `(8, 4)` (the certificate `JChk`). -/
theorem jord_ok : ∀ n < 2187, (mm (mm (elt n) (elt n)) (elt n) = cId ∨ JChk n) := by
  intro n hn
  by_cases h0 : n < 729
  · simpa using jord_ok_0 n h0
  · by_cases h1 : n < 1458
    · have := jord_ok_1 (n - 729) (by omega)
      rwa [show 729 + (n - 729) = n by omega] at this
    · have := jord_ok_2 (n - 1458) (by omega)
      rwa [show 1458 + (n - 1458) = n by omega] at this

/-- every `3`-element of `R` is `R`-conjugate into `P̄` -/
theorem exists_conj_Pbar (R : Subgroup GLt) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (hR : (Nat.card R).factorization 3 = 7) (a : GLt) (ha : a ∈ R) (k : ℕ)
    (hk : orderOf a = 3 ^ k) : ∃ g ∈ R, g⁻¹ * a * g ∈ Pbar := by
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
  exact ⟨g, g.2, Subgroup.mem_subgroupOf.1 hmem⟩

/-- Conjugation to `J0` from packed codes: if `P⁻¹ b P = J0` is verified on codes, `b` is
`GLt`-conjugate to `J0`. -/
theorem conj_of_codes (b : GLt) (c : ℕ) (hbn : cMat ((b : GLt) : Mat) = c) (P Pi : Mat)
    (e1 : mm (cMat Pi) (mm c (cMat P)) = cMat J0) (e2 : mm (cMat P) (cMat Pi) = cId)
    (e3 : mm (cMat Pi) (cMat P) = cId) : ∃ u : GLt, (((u⁻¹ * b * u : GLt)) : Mat) = J0 := by
  have hPPi : P * Pi = 1 := by
    apply cMat_inj; rw [cMat_mul, e2, cId_ok]
  have hPiP : Pi * P = 1 := by
    apply cMat_inj; rw [cMat_mul, e3, cId_ok]
  let u : GLt := ⟨P, Pi, hPPi, hPiP⟩
  have hu : ((u : GLt) : Mat) = P := rfl
  have hui : ((u⁻¹ : GLt) : Mat) = Pi := rfl
  refine ⟨u, ?_⟩
  rw [Units.val_mul, Units.val_mul, hui, hu, mul_assoc]
  apply cMat_inj; rw [cMat_mul, cMat_mul, hbn]
  exact e1


/-- an order-`9` element of `P̄` is conjugate to `J0` -/
theorem Pbar_conj_J0 (b : GLt) (hb : b ∈ Pbar) (hb3 : b ^ 3 ≠ 1) :
    ∃ u : GLt, (((u⁻¹ * b * u : GLt)) : Mat) = J0 := by
  obtain ⟨n, hn, hbn⟩ := mem_elt_of_mem b hb
  rcases jord_ok n hn with hc | hj
  · exfalso; apply hb3
    apply Units.ext; apply cMat_inj
    have : cMat (((b ^ 3 : GLt)) : Mat) = mm (mm (elt n) (elt n)) (elt n) := by
      rw [pow_succ, pow_two, Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, hbn]
    rw [this, hc, Units.val_one, cId_ok]
  · obtain ⟨e1, e2, e3⟩ := hj
    exact conj_of_codes b (elt n) hbn _ _ e1 e2 e3

/-- **`two_elem_sq_of_order9`.** If `R ≤ GL₁₂(𝔽₃)` contains `gen1, gen2, gen3` and has `3`-part
`3^7`, `a ∈ R` with `a⁹ = 1 ≠ a³`, and `y` of `2`-power order commutes with `a`, then `y² = 1`. -/
theorem two_elem_sq_of_order9 (R : Subgroup GLt) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (hR : (Nat.card R).factorization 3 = 7) (a : GLt) (ha : a ∈ R) (ha9 : a ^ 9 = 1)
    (ha3 : a ^ 3 ≠ 1) (y : GLt) (hy : y * a = a * y) (k : ℕ) (hk : y ^ 2 ^ k = 1) :
    y ^ 2 = 1 := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1
    (show orderOf a ∣ 3 ^ 2 from orderOf_dvd_of_pow_eq_one (by simpa using ha9))
  obtain ⟨g, -, hg⟩ := exists_conj_Pbar R h1 h2 h3 hR a ha j hj
  have hb3 : (g⁻¹ * a * g) ^ 3 ≠ 1 := by
    intro h
    apply ha3
    have e : (g⁻¹ * a * g) ^ 3 = g⁻¹ * a ^ 3 * g := by
      have := conj_pow (a := g⁻¹) (b := a) (i := 3)
      simpa using this
    rw [e] at h
    have : a ^ 3 = g * (g⁻¹ * a ^ 3 * g) * g⁻¹ := by group
    rw [this, h]; group
  obtain ⟨u, hu⟩ := Pbar_conj_J0 _ hg hb3
  obtain ⟨w, hJa⟩ : ∃ w : GLt, ((w⁻¹ * a * w : GLt) : Mat) = J0 :=
    ⟨g * u, by rw [show (g * u)⁻¹ * a * (g * u) = u⁻¹ * (g⁻¹ * a * g) * u by group]; exact hu⟩
  have hcomm : (w⁻¹ * y * w) * (w⁻¹ * a * w) = (w⁻¹ * a * w) * (w⁻¹ * y * w) := by
    calc (w⁻¹ * y * w) * (w⁻¹ * a * w) = w⁻¹ * (y * a) * w := by group
      _ = w⁻¹ * (a * y) * w := by rw [hy]
      _ = _ := by group
  have hY : ((w⁻¹ * y * w : GLt) : Mat) * J0 = J0 * ((w⁻¹ * y * w : GLt) : Mat) := by
    rw [← hJa, ← Units.val_mul, ← Units.val_mul, hcomm]
  have hk' : (w⁻¹ * y * w) ^ 2 ^ k = 1 := by
    have := conj_pow (a := w⁻¹) (b := y) (i := 2 ^ k)
    simp only [inv_inv] at this
    rw [this, hk]; group
  have hsq := sq_eq_one_of_comm _ hY k hk'
  have e : (w⁻¹ * y * w) ^ 2 = w⁻¹ * y ^ 2 * w := by
    have := conj_pow (a := w⁻¹) (b := y) (i := 2)
    simpa using this
  rw [e] at hsq
  have : y ^ 2 = w * (w⁻¹ * y ^ 2 * w) * w⁻¹ := by group
  rw [this, hsq]; group

end CFSG.LeanEval.Ore.M3B.L27
