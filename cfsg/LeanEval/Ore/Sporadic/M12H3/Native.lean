module

public import LeanEval.Ore.Sporadic.M12H3.Cover

public section

namespace CFSG.LeanEval.Ore.M12H3

open CFSG.GH74.M12.Hyp CFSG.RankThree.PartTwo.Toolkit.M12 CFSG.KC.M12Cent Subgroup

theorem sylow_P0 : ∃ Q : Sylow 3 G12, (Q : Subgroup G12) = P0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hP : IsPGroup 3 P0 := IsPGroup.of_card (n := 3) (by rw [card_P0]; norm_num)
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  refine ⟨Q, ?_⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 (Q.isPGroup')
  have hdvd : Nat.card (Q : Subgroup G12) ∣ 95040 := by
    have := Subgroup.card_subgroup_dvd_card (Q : Subgroup G12)
    rwa [CFSG.Sporadic.Mathieu.card_M12] at this
  rw [hn] at hdvd
  have hn3 : n ≤ 3 := by
    by_contra hcon
    have h4 : 3 ^ 4 ∣ 3 ^ n := pow_dvd_pow 3 (by omega)
    have := h4.trans hdvd
    omega
  have hle : Nat.card (Q : Subgroup G12) ≤ 27 := by
    rw [hn]
    calc 3 ^ n ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn3
      _ = 27 := by norm_num
  exact (Subgroup.eq_of_le_of_card_ge hQ (by rw [card_P0]; exact hle)).symm

theorem exists_conj_mem_P0 (y : G12) (hy : orderOf y = 3) : ∃ g : G12, g⁻¹ * y * g ∈ P0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨Q0, hQ0⟩ := sylow_P0
  have hz : IsPGroup 3 (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy]; norm_num)
  obtain ⟨Q', hQ'⟩ := hz.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G12 Q0 Q'
  refine ⟨g, ?_⟩
  have hy' : y ∈ (Q' : Subgroup G12) := hQ' (mem_zpowers y)
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    at hy'
  rw [← hQ0]
  simpa [MulAut.smul_def, mul_assoc] using hy'

/-- Every element of order 3 of native `M12` has centraliser of order 54 (3A) or 36 (3B). -/
theorem three_cent_native (y : G12) (hy : orderOf y = 3) :
    Nat.card (centralizer ({y} : Set G12)) = 54 ∨ Nat.card (centralizer ({y} : Set G12)) = 36 := by
  obtain ⟨g, hg⟩ := exists_conj_mem_P0 y hy
  set y' : G12 := g⁻¹ * y * g with hy'
  have hyy : y = g * y' * g⁻¹ := by rw [hy']; group
  have hord : orderOf y' = 3 := by
    have := orderOf_injective (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective y
    rw [← hy]
    rw [← this]
    simp [hy']
  have hne : y' ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  have hmem : tbl y'.1 ∈ PT := hg
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.1 hmem
  have hi27 : i < 27 := by rw [PT_len] at hi; exact hi
  have hc := PT_conj i (List.mem_range.2 hi27)
  have hgd : PT.getD i [] = tbl y'.1 := by rw [List.getD_eq_getElem _ _ hi, hiy]
  rw [hgd] at hc
  have hcard : Nat.card (centralizer ({y} : Set G12)) = Nat.card (centralizer ({y'} : Set G12)) := by
    rw [hyy]
    exact card_centralizer_conj g y'
  rw [hcard]
  rcases hc with h1 | h2 | h3
  · exact absurd (eq_iff_tbl.2 (h1.trans tblG_one.symm)) hne
  · left
    have he : wG (CW.getD i []) * y' * (wG (CW.getD i []))⁻¹ = wG repA := by
      rw [eq_iff_tbl, tbl_wG_conj, tbl_wG]
      exact h2
    rw [← card_centralizer_conj (wG (CW.getD i [])) y', he]
    exact cent_repA
  · right
    have he : wG (CW.getD i []) * y' * (wG (CW.getD i []))⁻¹ = wG repB := by
      rw [eq_iff_tbl, tbl_wG_conj, tbl_wG]
      exact h3
    rw [← card_centralizer_conj (wG (CW.getD i [])) y', he]
    exact cent_repB

end CFSG.LeanEval.Ore.M12H3

end
