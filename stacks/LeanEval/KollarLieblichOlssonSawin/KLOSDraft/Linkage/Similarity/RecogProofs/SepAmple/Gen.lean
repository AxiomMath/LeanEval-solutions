module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Finite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Vanishing

set_option maxSynthPendingDepth 3

/-!
# A finite generating family of sections of a base point free invertible sheaf (helpers)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.ProjectiveFromSections

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem nv_smul_subset (f : X ⟶ Spec (.of k)) (M : X.Modules) (c : k)
    (a : Stacks.Bertini.globalSections k f M) :
    nonvanishingLocus M ((c • a : Stacks.Bertini.globalSections k f M) : Γ(M, ⊤)) ⊆
      nonvanishingLocus M (a : Γ(M, ⊤)) :=
  nonvanishingLocus_smul_subset M (Stacks.Bertini.baseRingHom k f c) a

theorem exists_generating_family (f : X ⟶ Spec (.of k)) [IsProper f] [IsLocallyNoetherian X]
    [Nonempty X]
    (M : X.Modules) [IsInvertibleModule X M]
    (hbpf : ∀ x : X, ∃ s : Γ(M, ⊤), x ∈ nonvanishingLocus M s) :
    ∃ (r : ℕ) (t : Fin (r + 1) → Γ(M, ⊤)), GeneratesStalks t := by
  classical
  haveI : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  haveI := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f) M
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f M) :=
    LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f M).symm
  let b := Module.finBasis k (Stacks.Bertini.globalSections k f M)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨s₀, hs₀⟩ := hbpf x₀
  have hnz : ∀ s : Γ(M, ⊤), x₀ ∈ nonvanishingLocus M s →
      (s : Stacks.Bertini.globalSections k f M) ≠ 0 := by
    intro s hs h0
    have : x₀ ∈ nonvanishingLocus M (0 : Γ(M, ⊤)) := by
      have : s = 0 := h0
      rwa [this] at hs
    simp at this
  have hpos : 0 < Module.finrank k (Stacks.Bertini.globalSections k f M) := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨(s₀ : Stacks.Bertini.globalSections k f M), 0, hnz s₀ hs₀⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank k (Stacks.Bertini.globalSections k f M) = r + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  let b' := b.reindex (finCongr hr)
  refine ⟨r, fun i => (b' i : Γ(M, ⊤)), ?_⟩
  apply Stacks.AmpleImmersionReduction.generatesStalks_of_isOpenCover
  rw [TopologicalSpace.IsOpenCover, eq_top_iff]
  intro x _
  obtain ⟨s, hs⟩ := hbpf x
  have key : ∀ (S : Finset (Fin (r + 1))) (c : Fin (r + 1) → k),
      x ∈ nonvanishingLocus M ((∑ i ∈ S, c i • b' i : Stacks.Bertini.globalSections k f M) :
        Γ(M, ⊤)) → ∃ i, x ∈ nonvanishingLocus M (b' i : Γ(M, ⊤)) := by
    intro S c
    induction S using Finset.induction_on with
    | empty =>
      intro h
      simp only [Finset.sum_empty] at h
      have h' : x ∈ nonvanishingLocus M (0 : Γ(M, ⊤)) := h
      simp at h'
    | insert j S hj ih =>
      intro h
      rw [Finset.sum_insert hj] at h
      rcases nonvanishingLocus_add_subset M _ _ h with h1 | h1
      · exact ⟨j, nv_smul_subset f M (c j) (b' j) h1⟩
      · exact ih h1
  let s' : Stacks.Bertini.globalSections k f M := s
  obtain ⟨i, hi⟩ := key Finset.univ (fun i => b'.repr s' i)
    (by rw [b'.sum_repr]; exact hs)
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩

end KLOS.Lsim

end
