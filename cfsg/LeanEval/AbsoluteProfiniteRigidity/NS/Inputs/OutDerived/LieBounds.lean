module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived.Leaves
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAssembly

/-! # Derived-length bounds for `Out` of classical, Chevalley, Suzuki and large Ree groups

Proofs of the leaves `dl_classical`, `dl_chevalley`, `dl_suzuki`, `dl_largeRee` of `Leaves.lean`
(same statements), from the corpus Schreier theorems that carry explicit derived-series bounds. -/

public section

namespace NikolovSegal.OutDerived

open CFSG.Assembly.LowTwoRank CFSG.Blueprint

theorem dl_classical_proof {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : StatedClassicalModel G t n p f) : DL G 5 := by
  cases t with
  | PSL =>
    have hn : 2 ≤ n := h.1.2.2.1
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · obtain rfl : n = 2 := by omega
      exact DL.mono (CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.linear_two_classical_model_schreier
        h).1 (by norm_num)
    · exact DL.mono (CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.linear_higher_classical_model_schreier
        hge h).1 (by norm_num)
  | PSU =>
    exact DL.mono (CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.unitary_classical_model_schreier
      h).1 (by norm_num)
  | PSp =>
    have hn : 2 ≤ n := h.1.2.2.1
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · obtain rfl : n = 2 := by omega
      exact DL.mono (CFSG.ComponentClassification.CatalogueBSymplecticTwo.classical_model_two_schreier h).1
        (by norm_num)
    · exact DL.mono (CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.classical_model_schreier hge h).1
        (by norm_num)
  | POmegaOdd =>
    exact (CFSG.ComponentClassification.CatalogueBOrthogonalPointSchreier.orthogonal_geometry_classical_model_Schreier
      _ (.inl rfl) h).1
  | POmegaPlus =>
    exact (CFSG.ComponentClassification.CatalogueBOrthogonalPointSchreier.orthogonal_geometry_classical_model_Schreier
      _ (.inr (.inl rfl)) h).1
  | POmegaMinus =>
    exact (CFSG.ComponentClassification.CatalogueBOrthogonalPointSchreier.orthogonal_geometry_classical_model_Schreier
      _ (.inr (.inr rfl)) h).1
  | G2 | F4 | E6 | E7 | E8 | twistedE6 | trialityD4 | twistedB2 | twistedG2 | twistedF4 | Tits =>
    exact h.2.elim

theorem dl_chevalley_proof {G : Type} [Group G] {t : StatedLieTag} {p f : ℕ}
    (ht : t ∈ chevalleyExceptionalTags)
    (h : ChevalleyExceptionalModel G t p f) : DL G 5 := by
  obtain ⟨-, h3, h5, h2⟩ := CFSG.LieType.Chevalley.exceptional_Chevalley_model_Schreier G t p f ht h
  have hcases : t = .G2 ∨ t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8 ∨ t = .twistedE6 ∨
      t = .trialityD4 := by
    simpa [chevalleyExceptionalTags] using ht
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact DL.mono (h3 (Or.inl rfl)) (by norm_num)
  · exact h5 (Or.inl rfl)
  · exact DL.mono (h3 (Or.inr (Or.inl rfl))) (by norm_num)
  · exact DL.mono (h2 (Or.inl rfl)) (by norm_num)
  · exact DL.mono (h2 (Or.inr rfl)) (by norm_num)
  · exact h5 (Or.inr rfl)
  · exact DL.mono (h3 (Or.inr (Or.inr rfl))) (by norm_num)

theorem dl_suzuki_proof {G : Type} [Group G] {p f : ℕ} (h : SuzukiModel G p f) :
    DL G 3 :=
  (CFSG.LocalAnalysis.ComponentInitial.Suzuki_model_Schreier G p f h).1

theorem dl_largeRee_proof {G : Type} [Group G] {p f : ℕ}
    (h : ReeTitsModel G .twistedF4 p f) : DL G 3 :=
  (CFSG.LieType.Ree.ReeTag.large_Ree_model_Schreier G p f h).2.1

end NikolovSegal.OutDerived
