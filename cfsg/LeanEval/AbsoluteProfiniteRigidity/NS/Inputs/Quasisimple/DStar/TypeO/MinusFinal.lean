module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Minus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.MinusZ4
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Gen2

/-!
# `δ*`, type ²D, `n` odd, `q ≡ 3 (4)` (centre `ℤ/4`): node `qs-dstar-typeO-minus-z4`
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
  CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed CliffordAlgebra
  NikolovSegal.Quasisimple.DStar NikolovSegal.Quasisimple.DStar.TypeU CFSG.Open
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {n : ℕ} {b c : K}

theorem typeMinus_gap0 (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hn : 4 ≤ n) (hodd : Odd n)
    (h2 : (2 : K) ≠ 0) (hneg : ¬IsSquare (-1 : K)) (hK3 : 3 ≤ Nat.card K)
    {S : Type} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c))) :
    CentralGen2 S := by
  set q := spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)
  obtain ⟨hq, hker1, hker⟩ := spinToStatedProj_quadMinus (K := K) (b := b) (c := c) hn hirr
  have hQ : quadMinus n K b c ≠ 0 := (nondegenerate_quadMinus_of_finite n K hirr).ne_zero
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : Finite (spinGroup (quadMinus n K b c)) :=
    CFSG.LieType.Steinberg.finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadMinus hirr)
  have hn5 : 5 ≤ n := by obtain ⟨r, hr⟩ := hodd; omega
  obtain ⟨x, y, hxy⟩ := negOne_commutator_pairs
    (P1 := minusPair K b c (⟨0, by omega⟩ : Fin (n - 1))) (P2 := minusPair K b c ⟨1, by omega⟩)
    (P3 := minusPair K b c ⟨2, by omega⟩)
    (minusPair_orth (by simp [Fin.ext_iff])) (minusPair_orth (by simp [Fin.ext_iff]))
    (minusPair_orth (by simp [Fin.ext_iff])) hQ
  obtain ⟨X, Y, hXY⟩ := MinusZ4.exists_spin_commutator_neg h2 hirr hneg hn5 hodd
  have hNcen : CliffordAlgebra.spinGroup.negOne (quadMinus n K b c) hQ ∈
      Subgroup.center (spinGroup (quadMinus n K b c)) := negOne_mem_center hQ
  have hsec : ∀ (E : Type) [Group E] [Finite E] (π : E →* spinGroup (quadMinus n K b c)),
      Function.Surjective π → π.ker ≤ Subgroup.center E →
        ∃ s : spinGroup (quadMinus n K b c) →* E, ∀ g, π (s g) = g := by
    intro E _ _ π hπ hcen
    by_cases h4 : 4 ≤ Nat.card K
    · exact spinMinus_exists_section_of_central hirr hn h4 hπ hcen
    · exact spinMinus_three_exists_section_of_central' hirr (by omega) hn hπ hcen
  have hωker : ⁅X, Y⁆ ∈ q.ker := by
    rw [hker1]
    exact mem_of_spinAction_eq_smul (e := -1) fun v => by rw [hXY, neg_one_smul]
  refine exists_gen2_of_cover hperf q hq hker.le hsec e x y X Y (hxy ▸ hNcen) (hker ▸ hωker) ?_
  rw [hxy]
  intro z hz
  have h := hz
  rw [hker1] at h
  have h' : z ∈ ((scalarSpinM n K b c : Subgroup _) : Set (spinGroup (quadMinus n K b c))) := h
  rw [coe_scalarSpinM_eq_of_actsNeg hirr hXY] at h'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
  rcases h' with rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

universe u

/-- (`qs-dstar-typeO-minus-z4`) The `ℤ/4` case of `PΩ⁻_{2n}(K)`: `n` odd, `q ≡ 3 (4)`. -/
theorem typeMinus_gap (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hn : 4 ≤ n)
    {p f : ℕ} [Fact p.Prime] (hK : Nat.card K = p ^ f)
    (hgap : Odd n ∧ (p ^ f) % 4 = 3)
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c))) :
    CentralGen2 S := by
  have h2 : (2 : K) ≠ 0 := by
    intro h2
    have hev : Even (p ^ f) := by
      rw [← hK]; exact CFSG.LieType.Steinberg.CentralExt.SpinTorus.two_eq_zero_iff_even_card.1 h2
    have := hgap.2
    have := Nat.even_iff.1 hev
    omega
  have hneg : ¬IsSquare (-1 : K) := by
    haveI := Fintype.ofFinite K
    rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hK]
    omega
  have hK3 : 3 ≤ Nat.card K := by
    rw [hK]
    have := hgap.2
    have h1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    omega
  exact centralGen2_reduce hperf e fun T _ _ hT eT =>
    typeMinus_gap0 hirr hn hgap.1 h2 hneg hK3 hT eT

theorem typeTwistedD_leaf_catalog_gen2 (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedD r q).Valid) (hr : 4 ≤ r)
    {S : Type u} [Group S] [Finite S] (hperf : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* TauCeti.ValidLieTypeIndex.Group ⟨.twistedD r q, hv⟩) :
    CentralGen2 S := by
  by_cases hgap : Odd r ∧ (q.p ^ q.exponent) % 4 = 3
  · have hm := CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _)
    rcases hm.2 with ⟨⟨hp, hf, hn⟩, K, _, _, hK, b, c, hirr, ⟨φ⟩⟩ | ⟨h0, -⟩
    · haveI : Fact q.p.Prime := ⟨hp⟩
      exact typeMinus_gap hirr hr hK hgap hperf (e.trans φ)
    · omega
  · exact CentralGen.toGen2 (typeTwistedD_leaf_catalog r q hv hr hgap hperf e)

end NikolovSegal.Quasisimple.DStar.TypeO
