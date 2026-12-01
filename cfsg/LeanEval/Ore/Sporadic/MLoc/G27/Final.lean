module

public import LeanEval.Ore.Sporadic.MLoc.G27.Cover

/-!
# H_27b: assembly

`h27b_of_identities`: with the two Monster identities `idPow`, `idRel`, every element of order 27 of
`Gmat` is a commutator.  (Both order-27 classes of the Monster are real; the inverting element is found
inside `N(⟨tbw⟩)`; then `g = [α, g^13]`.)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open scoped Pointwise
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.AxisCount
  CFSG.YGroups.Y443 CFSG.YGroups.Y443Native

theorem comm_of_inv {G : Type*} [Group G] {g ι : G} (hg : g ^ 27 = 1) (h : ι⁻¹ * g * ι = g⁻¹) :
    g ∈ commutatorSet G := by
  refine ⟨ι⁻¹, g ^ 13, ?_⟩
  have h1 : ι⁻¹ * g ^ 13 * ι = (g⁻¹) ^ 13 := by
    have := conj_pow (a := ι⁻¹) (b := g) (i := 13)
    rw [inv_inv] at this
    rw [← this, h]
  have h26 : g ^ 26 = g⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact hg
  rw [commutatorElement_def]
  calc ι⁻¹ * g ^ 13 * ι⁻¹⁻¹ * (g ^ 13)⁻¹ = ι⁻¹ * g ^ 13 * ι * (g ^ 13)⁻¹ := by rw [inv_inv]
    _ = (g⁻¹) ^ 13 * (g ^ 13)⁻¹ := by rw [h1]
    _ = (g ^ 26)⁻¹ := by group
    _ = g := by rw [h26, inv_inv]

theorem rho_hEl (hI1 : hG ^ 9 = tbw ^ 2) : (rhoL hEl) ^ 9 = 1 ∧ (rhoL hEl) ^ 3 ≠ 1 := by
  have hs : SylFact := CFSG.KC.M3BS.m3bs_sylFact
  refine ⟨?_, rho_cube_ne hs (hEl_order hI1)⟩
  have hmem : hEl ^ 9 ∈ QQ.subgroupOf tbL := by
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow]
    show hG ^ 9 ∈ QQ
    rw [hI1]; exact Subgroup.pow_mem _ tbw_mem _
  rw [← map_pow]
  exact MonoidHom.mem_ker.1 (QQ_le_ker hmem)

theorem cover9 {g : tbL} (hg : orderOf g = 27) (hI1 : hG ^ 9 = tbw ^ 2) :
    ∃ x : tbL, rhoL (x⁻¹ * g * x) = rhoL hEl := by
  have hs : SylFact := CFSG.KC.M3BS.m3bs_sylFact
  obtain ⟨S, hSr, hScard, hS⟩ := CFSG.KC.M3BS.syl9_exists
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 rhoL.range := Sylow.ofCard (S.subgroupOf rhoL.range) (by
    rw [factorization_range hs, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSr).toEquiv, hScard])
  let y : rhoL.range := ⟨rhoL g, ⟨g, rfl⟩⟩
  have hg27 : g ^ (3 ^ 3) = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this; simpa using this
  have hy : IsPGroup 3 (Subgroup.zpowers y) := by
    refine isPGroup_zpowers_of_pow (k := 3) (Subtype.ext ?_)
    show (rhoL g) ^ (3 ^ 3) = 1
    rw [← map_pow, hg27, map_one]
  obtain ⟨k, hk⟩ := exists_conj_mem_sylow_pgroup P hy
  have hyS : ((k * y * k⁻¹ : rhoL.range) : GL (Fin 12) (ZMod 3)) ∈ S := Subgroup.mem_subgroupOf.1 hk
  have hy' : ((k * y * k⁻¹ : rhoL.range) : GL (Fin 12) (ZMod 3)) =
      (k : GL (Fin 12) (ZMod 3)) * rhoL g * (k : GL (Fin 12) (ZMod 3))⁻¹ := rfl
  have hy3 : ((k * y * k⁻¹ : rhoL.range) : GL (Fin 12) (ZMod 3)) ^ 3 ≠ 1 := by
    rw [hy', conj_pow]
    intro h
    apply rho_cube_ne hs hg
    have := congrArg (fun z => (k : GL (Fin 12) (ZMod 3))⁻¹ * z * (k : GL (Fin 12) (ZMod 3))) h
    simpa [mul_assoc] using this
  obtain ⟨g1, hg1⟩ := hS _ hyS hy3
  obtain ⟨a, ha⟩ := k.2
  refine ⟨a⁻¹ * g1, ?_⟩
  have e : hEl = ⟨evalG letterG (CFSG.KC.M3BF.slpWT CFSG.KC.M3BS.hProg), tbL_mem_evalG _⟩ :=
    Subtype.ext eval_slp_h.symm
  rw [e, ← hg1, hy']
  simp only [map_mul, map_inv, ha]
  group

theorem inverted_of_order27 (hI1 : hG ^ 9 = tbw ^ 2) (hR : hG * bG * hG = bG * tbSys.nf c0E)
    (g : Gmat) (hg : orderOf g = 27) : ∃ ι : Gmat, ι⁻¹ * g * ι = g⁻¹ := by
  have hs : SylFact := CFSG.KC.M3BS.m3bs_sylFact
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hg27 : g ^ (3 ^ 3) = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this; simpa using this
  obtain ⟨c, hc⟩ := exists_conj_mem_tbL_pgroup hs (isPGroup_zpowers_of_pow (k := 3) hg27)
  let g1 : tbL := ⟨c * g * c⁻¹, hc⟩
  have hg1 : orderOf g1 = 27 := by
    rw [← hg, ← Subgroup.orderOf_coe g1]
    exact MulEquiv.orderOf_eq (MulAut.conj c) g
  obtain ⟨x, hx⟩ := cover9 hg1 hI1
  set g2 : tbL := x⁻¹ * g1 * x with hg2
  have hg2o : orderOf g2 = 27 := by
    rw [← hg1, hg2]
    exact (MulEquiv.orderOf_eq (MulAut.conj x⁻¹) g1)
  have hg2p : g2 ^ (3 ^ 3) = 1 := by
    have := pow_orderOf_eq_one g2
    rw [hg2o] at this; simpa using this
  have hQn : (QQ.subgroupOf tbL).Normal := normal_QQ
  have hQcard : Nat.card (QQ.subgroupOf tbL) = 3 ^ 13 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_tbL).toEquiv, card_QQ]
  have hh9 : hEl ^ 9 ∈ QQ.subgroupOf tbL := by
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow]
    show hG ^ 9 ∈ QQ
    rw [hI1]; exact Subgroup.pow_mem _ tbw_mem _
  obtain ⟨hu9, hu3⟩ := rho_hEl hI1
  obtain ⟨n, q, hq, hnq⟩ := conj_into_coset rhoL (QQ.subgroupOf tbL) QQ_le_ker hQcard
    (factorization_ker hs) hEl g2 (isPGroup_zpowers_of_pow hg2p) hx hu9 hu3 hh9
  obtain ⟨v, hv⟩ := exists_nf_of_mem (Subgroup.mem_subgroupOf.1 hq)
  -- the conjugating element in `Gmat`
  let d : Gmat := ((n * x⁻¹ : tbL) : Gmat) * c
  have hd : hG * tbSys.nf v = d * g * d⁻¹ := by
    have e1 : (((n * g2 * n⁻¹ : tbL)) : Gmat) = hG * (q : Gmat) := by
      rw [hnq]; rfl
    rw [← hv, ← e1]
    simp only [hg2, g1, d, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hord : orderOf (hG * tbSys.nf v) = 27 := by
    rw [hd, ← hg]
    exact MulEquiv.orderOf_eq (MulAut.conj d) g
  obtain ⟨ι, hι⟩ := coset27 isAct_hG isAct_bG hI1 hR v hord
  refine ⟨d⁻¹ * ι * d, ?_⟩
  rw [hd] at hι
  calc (d⁻¹ * ι * d)⁻¹ * g * (d⁻¹ * ι * d)
      = d⁻¹ * (ι⁻¹ * (d * g * d⁻¹) * ι) * d := by group
    _ = d⁻¹ * (d * g * d⁻¹)⁻¹ * d := by rw [hι]
    _ = g⁻¹ := by group

theorem h27b_of_identities
    (h1 : gw b1iW = tbb₁⁻¹) (h2 : gw b2iW = tbb₂⁻¹)
    (hid1 : gw idPow.1 = gw idPow.2) (hid2 : gw idRel.1 = gw idRel.2) :
    ∀ g : Gmat, orderOf g = 27 → g ∈ commutatorSet Gmat := by
  intro g hg
  have hI1 := hpow_of h1 h2 hid1
  have hR := hrel_of h1 h2 hid2
  obtain ⟨ι, hι⟩ := inverted_of_order27 hI1 hR g hg
  exact comm_of_inv (by have := pow_orderOf_eq_one g; rwa [hg] at this) hι

end CFSG.LeanEval.Ore.M.G27
