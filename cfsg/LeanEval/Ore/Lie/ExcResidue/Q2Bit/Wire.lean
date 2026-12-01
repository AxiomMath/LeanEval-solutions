module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Pending
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.RealF4
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.FpfE6
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.FpfF4
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-! Ore for `AdjointQuotient E6 𝔽₂` and `AdjointQuotient F4 𝔽₂`, the bit lemma as a hypothesis. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore CFSG.LeanEval.Ore.ExcSmall

theorem e6_commutator (hb : BitE6) (g : adjointGroup Tag.E6 F2)
    (hg : g ∉ Subgroup.center (adjointGroup Tag.E6 F2)) :
    g ∈ commutatorSet (adjointGroup Tag.E6 F2) := by
  obtain ⟨π, hπ⟩ := exists_twoHom_E6
  exact rg_mem_commutatorSet_gen _ π (twoHom_levi_E6 hπ) SE6 (fpf_E6' hπ).1 (fpf_E6' hπ).2
    (fun A => Even2 A.2) (fun A hA => by
      obtain ⟨P, Q, ε, h1, h2⟩ := cov_E6 A hA
      exact ⟨P, Q, ε, Or.inl h1, h2⟩) g (by
      obtain ⟨k, x, hx, A, hA, y, hy, e⟩ := core_E6 hb hπ g hg
      exact ⟨k, x, hx, A, hA, y, hy, e⟩)

theorem f4_commutator (hb : BitF4) (g : adjointGroup Tag.F4 F2)
    (hg : g ∉ Subgroup.center (adjointGroup Tag.F4 F2)) :
    g ∈ commutatorSet (adjointGroup Tag.F4 F2) := by
  obtain ⟨π, hπ⟩ := exists_twoHom_F4
  exact rg_mem_commutatorSet_gen _ π (twoHom_levi_F4 hπ) SF4 (fpf_F4' hπ).1 (fpf_F4' hπ).2
    (fun A => Even2 A.2) (cov_F4 (real_F4' hπ)) g (by
      obtain ⟨k, x, hx, A, hA, y, hy, e⟩ := core_F4 hb hπ g hg
      exact ⟨k, x, hx, A, hA, y, hy, e⟩)

theorem e6_two_adjointQuotient (hb : BitE6) :
    commutatorSet (AdjointQuotient Tag.E6 (ZMod 2)) = Set.univ := by
  classical
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.E6 (ZMod 2))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.E6 (ZMod 2)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 (e6_commutator hb g hgc)
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

theorem f4_two_adjointQuotient (hb : BitF4) :
    commutatorSet (AdjointQuotient Tag.F4 (ZMod 2)) = Set.univ := by
  classical
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.F4 (ZMod 2))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.F4 (ZMod 2)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 (f4_commutator hb g hgc)
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

/-- **E6(2)**, with the bit lemma discharged by `Q2Par`. -/
theorem e6_two_adjointQuotient_closed :
    commutatorSet (AdjointQuotient Tag.E6 (ZMod 2)) = Set.univ :=
  e6_two_adjointQuotient bitE6_of_thm

/-- **F4(2)**, with the bit lemma discharged by `Q2Par`. -/
theorem f4_two_adjointQuotient_closed :
    commutatorSet (AdjointQuotient Tag.F4 (ZMod 2)) = Set.univ :=
  f4_two_adjointQuotient bitF4_of_thm

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
