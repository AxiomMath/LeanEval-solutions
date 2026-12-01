module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredAsm

/-!
# Assembly for the `Dred` leaf, part 2: `dred_of_cert`
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

/-- **`exists_conj_repD` from certificates** (for a fixed `k`): a tree certificate `hO` for the
orbit of `A = repA k` under `H = C_{ρ(H0)}(y1)` (`N1` conjugates), a tree certificate `hT` for
`C_H(A)` (`N2` elements, `N1 · N2 = 2^14·3^4·5`), and a table of conjugators for the residual
`D`. -/
theorem dred_of_cert (hR : RepsOk) (k : ℕ) (wA : List ℤ) (hwA : repA k = Wg wA)
    (hAlet : letterOk wA) (wH wK : List (List ℤ)) {gc gi gk : List ℕ} (hH : GenH wH gc gi) (hK : GenK wK wA gk)
    {N1 N2 : ℕ} {E1 par1 lab1 perm1 E2 par2 lab2 perm2 cj ri : ℕ → ℕ}
    (hO : TreeChk (Wc wA) (stepOC gc gi) wH.length N1 E1 par1 lab1 perm1)
    (hT : TreeChk cId (stepKC gk) wK.length N2 E2 par2 lab2 perm2)
    (hN : N1 * N2 = 6635520) (hN2 : N2 < 8192)
    (htab : ∀ n < N2, E2 n ≠ cId → (∃ m < 12, sqIter (E2 n) m = Wc wY1) →
      ri n < 5 ∧ kOf (ri n) = k ∧ cj n < N2 ∧
        mm (E2 (cj n)) (E2 n) = mm (cRep (ri n)) (E2 (cj n))) :
    ∀ D ∈ rhoH0.range, D * repA k = repA k * D → ∀ e : ℕ, D ^ 2 ^ e = 1 →
      D ^ 2 ^ (e - 1) = y1 → D ≠ 1 →
      ∃ c ∈ rhoH0.range, c * repA k = repA k * c ∧
        ∃ i < 5, kOf i = k ∧ c * D * c⁻¹ = repD i := by
  have hcA : cMat ((repA k : GLt) : Mat) = Wc wA := by rw [hwA]; exact cMat_Wg _ hAlet
  have hy1c : cMat ((y1 : GLt) : Mat) = Wc wY1 := cMat_Wg _ hR.1
  -- generators lie in `Hy` and in `Hy ⊓ C(A)`
  have hmemH : ∀ l < wH.length, Wg (wH.getD l []) ∈ Hy := by
    intro l hl
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hH.2.2 l hl
    exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2
      (Wg_comm h1 hR.1 h3), gen_range_mem _⟩
  have hmemK : ∀ l < wK.length, Wg (wK.getD l []) ∈ Hy ⊓ Subgroup.centralizer {repA k} := by
    intro l hl
    obtain ⟨-, h1, h3, h4⟩ := hK.2 l hl
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2
      (Wg_comm h1 hR.1 h3), gen_range_mem _⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    rw [hwA]; exact Wg_comm h1 hAlet h4
  -- the orbit bound
  have hO' : TreeChk (cMat ((repA k : GLt) : Mat)) (stepOC gc gi) wH.length N1 E1 par1 lab1 perm1 := by
    rw [hcA]; exact hO
  have horb := tree_orbit hmemH hH hO'
  have hHy : Nat.card Hy ≤ 6635520 := le_trans card_Hy_le (by norm_num)
  have hN1 : 0 < N1 := by
    rcases Nat.eq_zero_or_pos N1 with h0 | h0
    · rw [h0] at hN; omega
    · exact h0
  have hcard : Nat.card ↥(Hy ⊓ Subgroup.centralizer {repA k}) ≤ N2 := by
    have : Nat.card ↥(Hy ⊓ Subgroup.centralizer {repA k}) * N1 ≤ N2 * N1 := by
      calc _ = N1 * Nat.card ↥(Hy ⊓ Subgroup.centralizer {repA k}) := by ring
        _ ≤ Nat.card Hy := horb
        _ ≤ 6635520 := hHy
        _ = N2 * N1 := by rw [← hN]; ring
    exact Nat.le_of_mul_le_mul_right this hN1
  -- the subgroup tree
  have hstep : ∀ l < wK.length, ∀ x, x ∈ Hy ⊓ Subgroup.centralizer {repA k} →
      x * Wg (wK.getD l []) ∈ Hy ⊓ Subgroup.centralizer {repA k} ∧
        cMat (((x * Wg (wK.getD l []) : GLt)) : Mat) = stepKC gk (cMat (x : Mat)) l := by
    intro l hl x hx
    refine ⟨Subgroup.mul_mem _ hx (hmemK l hl), ?_⟩
    rw [Units.val_mul, cMat_mul, cMat_Wg _ (hK.2 l hl).2.1, stepKC, (hK.2 l hl).1]
  obtain ⟨hreach, -, hcover⟩ := tree_K (S := Hy ⊓ Subgroup.centralizer {repA k})
    (stepF := fun x l => x * Wg (wK.getD l [])) (stepC := stepKC gk) hstep hT
  have hcover' := hcover hcard
  intro D hD hDA e hDe hy hD1
  have hyne := y1_ne_one hR
  have hDy : D * y1 = y1 * D := by
    rw [← hy]; exact (Commute.pow_right (Commute.refl D) _).eq
  have hDS : D ∈ Hy ⊓ Subgroup.centralizer {repA k} :=
    Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 hDy, hD⟩,
      Subgroup.mem_centralizer_singleton_iff.2 hDA⟩
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      simp only [pow_zero, pow_one] at hDe
      exact absurd hDe hD1
    · exact h0
  have hord : orderOf D = 2 ^ e := by
    have hd : orderOf D ∣ 2 ^ e := orderOf_dvd_of_pow_eq_one hDe
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have hje : j = e := by
      by_contra hne
      have hjm : j ≤ e - 1 := by omega
      have h1 : D ^ 2 ^ (e - 1) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hj']
        exact Nat.pow_dvd_pow 2 hjm
      exact hyne (hy.symm.trans h1)
    rw [hj', hje]
  have hdvd : orderOf D ∣ Nat.card ↥(Hy ⊓ Subgroup.centralizer {repA k}) := by
    have := orderOf_dvd_natCard (⟨D, hDS⟩ : ↥(Hy ⊓ Subgroup.centralizer {repA k}))
    rwa [Subgroup.orderOf_mk] at this
  have hle : 2 ^ e ≤ N2 := by
    rw [← hord]
    exact (Nat.le_of_dvd Nat.card_pos hdvd).trans hcard
  have he13 : e < 13 := by
    by_contra hh
    have : 2 ^ 13 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨n, hn, hnc⟩ := hcover' D hDS
  have hne : E2 n ≠ cId := by
    intro h0
    apply hD1
    apply Units.ext
    apply cMat_inj
    rw [hnc, h0, Units.val_one, cId_ok]
  have hrel : ∃ m < 12, sqIter (E2 n) m = Wc wY1 :=
    ⟨e - 1, by omega, by rw [← hnc, ← cMat_sqIter, hy, hy1c]⟩
  obtain ⟨hi5, hik, hj, hcj⟩ := htab n hn hne hrel
  obtain ⟨x, hxS, hxc⟩ := hreach (cj n) hj
  have hxD : x * D = repD (ri n) * x := by
    apply Units.ext
    apply cMat_inj
    rw [Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, hxc, hnc, ← hR.2.2.2 _ hi5]
    exact hcj
  exact ⟨x, (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hxS).1).2,
    Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 hxS).2, ri n, hi5, hik,
    by rw [mul_inv_eq_iff_eq_mul]; exact hxD⟩

end CFSG.LeanEval.Ore.M
