module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeNegOne
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeTorus
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeSq
public import LeanEval.Ore.Lie.ExcResidue.RGOuter
public import LeanEval.Ore.Lie.ExcResidue.PathHomNorm
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-! `E6(3)`: Ore for `AdjointQuotient E6 𝔽₃` from the RG assembly with outer sources and the square bit. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem e6_three_adjointQuotient :
    commutatorSet (AdjointQuotient Tag.E6 (ZMod 3)) = Set.univ := by
  classical
  obtain ⟨ε, π, hπ, hx', hy'⟩ := path_hom_ct_norm (K := ZMod 3) (τ := Tag.E6) (node := nodeE6)
    isPath_E6 pathRootsOK_E6 (Or.inr commConstBound_E6)
  have hx : ∀ i : Fin 5, π (tU (ZMod 3) 5 i) = xUnit Tag.E6 (ZMod 3) (nodeE6 i) 1 :=
    fun i => hx' i 1
  have hy : ∀ i : Fin 5, π (tD (ZMod 3) 5 i) = yUnit Tag.E6 (ZMod 3) (nodeE6 i) 1 :=
    fun i => hy' i 1
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hK : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.E6 (ZMod 3))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.E6 (ZMod 3)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨k, v, u, a, hv, hu, hkg, ha⟩ := exists_conj_vtu_sq_E6E8 (τ := Tag.E6) (Or.inl rfl)
      (K := ZMod 3) hK ⟨1, by decide⟩ eE6 invCartanRow_E6 g hgc
    have hcomm := rg_outer_mem_commutatorSet
      {t | ∃ a : Fin Tag.E6.rank → (ZMod 3)ˣ, IsSquare (∏ i, a i ^ eE6 i) ∧ rootDiagUnit Tag.E6 a = t}
      isPath_E6 pathRootsOK_E6 hπ (fun A => hcov_E6_F3 hπ hx' hy' A)
      (fun t ⟨a, ha, hat⟩ => by
        obtain ⟨D, hD⟩ := torus_sq_le_pi_E6 hx' hy' a ha
        exact ⟨D, hD.trans hat⟩) g ⟨k, v, hv, rootDiagUnit Tag.E6 a, ⟨a, ha, rfl⟩, u, hu, hkg⟩
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue.E6Three
