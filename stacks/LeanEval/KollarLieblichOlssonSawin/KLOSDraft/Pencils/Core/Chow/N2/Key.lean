module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.DimV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Topo

set_option maxSynthPendingDepth 3

/-!
# N2.5/N2.6: the Chevalley + density argument

If `T ⊆ V` is irreducible closed, lies over a prime divisor `D_i` (`i ∈ J'`) and is not contained in
`χ⁻¹ B`, then `p(T)` is not dense in `Z₂`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

/-- For a nonempty open `O ∋ p ξ` (in the sense `O ∩ Z₂`), cofinitely many `z j` lie in `O`. -/
theorem exists_z_mem_open {O : Set m.fam.Z} (hO : IsOpen O) (hθ : pullback.snd f m.fam.g m.ξ ∈ O)
    (i : CodimOne X) : ∃ j ∈ m.J', j ≠ i ∧ m.fam.z j ∈ O := by
  have hcl : IsClosed (pullback.snd f m.fam.g ⁻¹' (m.Z₂ ∩ Oᶜ)) := by
    refine IsClosed.preimage (pullback.snd f m.fam.g).continuous (isClosed_closure.inter hO.isClosed_compl)
  have hnot : ¬ closure {m.ξ} ⊆ pullback.snd f m.fam.g ⁻¹' (m.Z₂ ∩ Oᶜ) := fun h =>
    (h (subset_closure rfl)).2 hθ
  have hfin := m.finite_of_closed _ hcl hnot
  obtain ⟨j, hj, hji, hjn⟩ : ∃ j ∈ m.J', j ≠ i ∧
      j ∉ {j ∈ m.J' | m.fam.v j ∈ pullback.snd f m.fam.g ⁻¹' (m.Z₂ ∩ Oᶜ)} := by
    have := (m.infinite.diff (hfin.union (Set.finite_singleton i))).nonempty
    obtain ⟨j, hj, hjn⟩ := this
    refine ⟨j, hj, fun h => hjn (Or.inr h), fun h => hjn (Or.inl h)⟩
  refine ⟨j, hj, hji, ?_⟩
  have hz : pullback.snd f m.fam.g (m.fam.v j) = m.fam.z j := m.fam.snd_v j (m.subset hj)
  have hZ2 : m.fam.z j ∈ m.Z₂ := by
    rw [← hz, Z₂, ← m.closure_image_snd_V]
    exact subset_closure ⟨_, m.v_mem_V hj, rfl⟩
  by_contra hzO
  exact hjn ⟨hj, by simp only [Set.mem_preimage, hz]; exact ⟨hZ2, hzO⟩⟩

/-- **Key lemma.** -/
theorem not_dense_image [IsProper f] {i : CodimOne X} (hi : i ∈ m.J') {T : Set (fprod f m.fam.g)}
    (hT : IsIrreducible T) (hTc : IsClosed T) (hTV : T ⊆ m.V)
    (hTi : ∀ t ∈ T, pullback.fst f m.fam.g t ∈ closure {i.1}) {t0 : fprod f m.fam.g}
    (ht0 : t0 ∈ T) (hB : pullback.fst f m.fam.g t0 ∉ m.B) :
    closure (pullback.snd f m.fam.g '' T) ≠ m.Z₂ := by
  intro hcl
  set p := pullback.snd f m.fam.g with hp
  set χ := pullback.fst f m.fam.g with hχ
  have hBc : IsClosed m.B := m.isCodimTwo.1
  have hU : IsOpen (χ ⁻¹' m.Bᶜ) := hBc.isOpen_compl.preimage χ.continuous
  have hnoe : TopologicalSpace.NoetherianSpace (fprod f m.fam.g) := inferInstance
  have hTcon : IsConstructible T := isConstructible_compl.1
    ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hTc.isOpen_compl)
  have hUcon : IsConstructible (χ ⁻¹' m.Bᶜ) :=
    (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hU
  have hT0con : IsConstructible (T ∩ χ ⁻¹' m.Bᶜ) := hTcon.inter hUcon
  have himg : IsConstructible (p '' (T ∩ χ ⁻¹' m.Bᶜ)) :=
    Scheme.Hom.isConstructible_image p hT0con
  have hT0sub : T ⊆ closure (T ∩ χ ⁻¹' m.Bᶜ) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen hT.isPreirreducible hU ⟨t0, ht0, hB⟩
  have hdense : closure (p '' (T ∩ χ ⁻¹' m.Bᶜ)) = m.Z₂ := by
    apply Set.Subset.antisymm
    · rw [← hcl]
      exact closure_mono (Set.image_mono Set.inter_subset_left)
    · rw [← hcl]
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨t, htT, rfl⟩
      exact image_closure_subset_closure_image p.continuous ⟨t, hT0sub htT, rfl⟩
  have hsubZ : p '' (T ∩ χ ⁻¹' m.Bᶜ) ⊆ closure {p m.ξ} := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← m.closure_image_snd_V]
    exact subset_closure ⟨t, hTV ht.1, rfl⟩
  obtain ⟨O, hO, hθO, hOsub⟩ := KLOS.Chow.N2.exists_open_of_isConstructible himg (p m.ξ) hsubZ (by
    have : p m.ξ ∈ m.Z₂ := subset_closure rfl
    rwa [← hdense] at this)
  obtain ⟨j, hj, hji, hjO⟩ := m.exists_z_mem_open hO hθO i
  have hzmem : m.fam.z j ∈ O ∩ closure {p m.ξ} := by
    refine ⟨hjO, ?_⟩
    rw [← m.fam.snd_v j (m.subset hj), ← m.closure_image_snd_V]
    exact subset_closure ⟨_, m.v_mem_V hj, rfl⟩
  obtain ⟨t, ⟨htT, htB⟩, hpt⟩ := hOsub hzmem
  have htV : t ∈ m.V := hTV htT
  have htcl : t ∈ closure {m.fam.v j} := by
    rw [← m.V_inter_fibre hj]
    exact ⟨htV, hpt⟩
  have hχj : χ t ∈ closure {j.1} := by
    have := image_closure_subset_closure_image χ.continuous (s := {m.fam.v j}) ⟨t, htcl, rfl⟩
    simpa [hχ, m.fam.fst_v j (m.subset hj)] using this
  exact htB (m.pairwise i (m.subset hi) j (m.subset hj) (Ne.symm hji) ⟨hTi t htT, hχj⟩)

end KLOS.Chow.MinimalFamily

end
