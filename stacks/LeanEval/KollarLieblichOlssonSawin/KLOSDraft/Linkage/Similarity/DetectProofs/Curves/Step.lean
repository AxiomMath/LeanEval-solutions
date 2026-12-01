module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.DimStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# One cutting step: a general section drops the dimension

For an invertible `M` that is globally generated, a closed `Y` in a noetherian finite-dimensional
scheme and an infinite base field `k`, some section `s ∈ Γ(M, ⊤)` satisfies
`dim (Y ∩ Z(s)) + 1 ≤ dim Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim.Avoid

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (M : X.Modules)

/-- The sections vanishing at `x` form a `k`-subspace. -/
def zeroAtSubmodule (x : X) : @Submodule k Γ(M, ⊤) _ _ (kModule f M) :=
  letI := kModule f M
  { carrier := {s | x ∈ zeroSetOf M s}
    zero_mem' := by
      simp [zeroSetOf]
    add_mem' := by
      intro s t hs ht
      simp only [Set.mem_setOf_eq, zeroSetOf, Set.mem_compl_iff, not_not] at hs ht ⊢
      intro hx
      rcases Stacks.Ample.nonvanishingLocus_add_subset M s t hx with h | h
      · exact hs h
      · exact ht h
    smul_mem' := by
      intro c s hs
      simp only [Set.mem_setOf_eq, zeroSetOf, Set.mem_compl_iff, not_not] at hs ⊢
      intro hx
      exact hs (Stacks.Ample.nonvanishingLocus_smul_subset M (algebraMapΓ f c) s hx) }

theorem mem_zeroAtSubmodule {x : X} {s : Γ(M, ⊤)} :
    s ∈ zeroAtSubmodule f M x ↔ x ∈ zeroSetOf M s := Iff.rfl


theorem isClosed_zeroSetOf [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (s : Γ(M, ⊤)) : IsClosed (zeroSetOf M s) := by
  unfold zeroSetOf
  rw [isClosed_compl_iff]
  haveI : Stacks.Ample.IsInvertibleModule X M := inferInstance
  exact Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X M s

include f in
/-- **One cutting step.** -/
theorem exists_section_cut [Infinite k] [TopologicalSpace.NoetherianSpace X]
    (hdim : topologicalKrullDim X ≠ ⊤) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (hbpf : ∀ x : X, ∃ s : Γ(M, ⊤), x ∉ zeroSetOf M s) {Y : Set X} (hY : IsClosed Y) :
    ∃ s : Γ(M, ⊤), topologicalKrullDim (Y ∩ zeroSetOf M s : Set X) + 1 ≤ topologicalKrullDim Y := by
  obtain ⟨E, hEY, hEgen⟩ := exists_finite_generics hY
  letI := kModule f M
  have hne : ∀ η : E, zeroAtSubmodule f M η.1 ≠ ⊤ := by
    intro η h
    obtain ⟨s, hs⟩ := hbpf η.1
    exact hs ((mem_zeroAtSubmodule f M).1 (h ▸ Submodule.mem_top))
  obtain ⟨s, hs⟩ := KLOS.exists_notMem_of_ne_top (fun η : E => zeroAtSubmodule f M η.1) hne
  refine ⟨s, dim_inter_add_one_le hdim hY (isClosed_zeroSetOf M s) hEY hEgen ?_⟩
  intro η hη hmem
  exact hs ⟨η, hη⟩ ((mem_zeroAtSubmodule f M).2 hmem)


theorem ciSet_cons {r : ℕ} (M : Fin (r + 1) → X.Modules) (s0 : Γ(M 0, ⊤))
    (s' : ∀ i : Fin r, Γ(M i.succ, ⊤)) :
    ciSet M (Fin.cons s0 s' : ∀ i, Γ(M i, ⊤)) =
      zeroSetOf (M 0) s0 ∩ ciSet (fun i : Fin r => M i.succ) s' := by
  ext x
  simp only [ciSet, Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]

include f in
/-- **Iterated cutting.** -/
theorem exists_tuple_cut [Infinite k] [TopologicalSpace.NoetherianSpace X]
    (hdim : topologicalKrullDim X ≠ ⊤) {r : ℕ} (M : Fin r → X.Modules)
    [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M i)]
    (hbpf : ∀ i, ∀ x : X, ∃ s : Γ(M i, ⊤), x ∉ zeroSetOf (M i) s) {Y : Set X} (hY : IsClosed Y) :
    ∃ s : ∀ i, Γ(M i, ⊤),
      topologicalKrullDim (Y ∩ ciSet M s : Set X) + r ≤ topologicalKrullDim Y := by
  induction r generalizing Y with
  | zero =>
    refine ⟨fun i => i.elim0, ?_⟩
    have : ciSet M (fun i => i.elim0) = Set.univ := by
      ext x; simp [ciSet]
    rw [this, Set.inter_univ]
    simp
  | succ r ih =>
    obtain ⟨s0, hs0⟩ := exists_section_cut f (M 0) hdim (hbpf 0) hY
    obtain ⟨s', hs'⟩ := ih (fun i => M i.succ) (fun i => hbpf i.succ)
      (hY.inter (isClosed_zeroSetOf (M 0) s0))
    refine ⟨Fin.cons s0 s', ?_⟩
    rw [ciSet_cons, ← Set.inter_assoc]
    calc topologicalKrullDim ((Y ∩ zeroSetOf (M 0) s0) ∩ ciSet (fun i : Fin r => M i.succ) s' : Set X)
          + ((r + 1 : ℕ) : WithBot ℕ∞)
        = (topologicalKrullDim ((Y ∩ zeroSetOf (M 0) s0) ∩ ciSet (fun i : Fin r => M i.succ) s' : Set X)
          + r) + 1 := by push_cast; rw [add_assoc]
      _ ≤ topologicalKrullDim (Y ∩ zeroSetOf (M 0) s0 : Set X) + 1 := add_le_add_left hs' 1
      _ ≤ topologicalKrullDim Y := hs0

end KLOS.Lsim.Avoid

end
