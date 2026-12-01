module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Wire

set_option maxSynthPendingDepth 3

/-!
# N2: basic facts about a `MinimalFamily`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

theorem V_isClosed : IsClosed m.V := isClosed_closure

theorem V_isIrreducible : IsIrreducible m.V := isIrreducible_singleton.closure

theorem xi_mem_V : m.ξ ∈ m.V := subset_closure rfl

theorem v_mem_V {j : CodimOne X} (hj : j ∈ m.J') : m.fam.v j ∈ m.V := m.mem j hj

theorem closure_v_subset_V {j : CodimOne X} (hj : j ∈ m.J') : closure {m.fam.v j} ⊆ m.V :=
  closure_minimal (Set.singleton_subset_iff.2 (m.v_mem_V hj)) m.V_isClosed

/-- Points of `closure {v j}` lie over `z j`. -/
theorem snd_of_mem_closure_v {j : CodimOne X} (hj : j ∈ m.J') {x : fprod f m.fam.g}
    (hx : x ∈ closure {m.fam.v j}) : pullback.snd f m.fam.g x = m.fam.z j := by
  have h1 : pullback.snd f m.fam.g x ∈ closure {pullback.snd f m.fam.g (m.fam.v j)} := by
    have := image_closure_subset_closure_image (pullback.snd f m.fam.g).continuous
      (s := {m.fam.v j}) ⟨x, hx, rfl⟩
    simpa using this
  rw [m.fam.snd_v j (m.subset hj)] at h1
  rw [(m.fam.isClosed_z j (m.subset hj)).closure_eq] at h1
  exact h1

/-- `V ∩ P_{z j} = closure {v j}`. -/
theorem V_inter_fibre {j : CodimOne X} (hj : j ∈ m.J') :
    m.V ∩ fibreOver f m.fam.g (m.fam.z j) = closure {m.fam.v j} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxV, hxf⟩
    rw [← m.fam.fibre_eq j (m.subset hj)]
    exact ⟨m.V_subset_W hxV, hxf⟩
  · intro x hx
    exact ⟨m.closure_v_subset_V hj hx, m.snd_of_mem_closure_v hj hx⟩

theorem closure_image_snd_V :
    closure (pullback.snd f m.fam.g '' m.V) = closure {pullback.snd f m.fam.g m.ξ} := by
  unfold V
  rw [closure_image_closure (pullback.snd f m.fam.g).continuous]
  simp

theorem closure_image_fst_closure_v (j : CodimOne X) (hj : j ∈ m.J) :
    closure (pullback.fst f m.fam.g '' closure {m.fam.v j}) = closure {j.1} := by
  rw [closure_image_closure (pullback.fst f m.fam.g).continuous]
  simp [m.fam.fst_v j hj]

/-- The points `v j` (`j ∈ J'`) are dense in `V`. -/
theorem V_subset_closure_v : m.V ⊆ closure (m.fam.v '' m.J') := by
  by_contra h
  have hfin := m.finite_of_closed _ isClosed_closure h
  refine m.infinite (hfin.subset fun j hj => ⟨hj, subset_closure ⟨j, hj, rfl⟩⟩)

end KLOS.Chow.MinimalFamily

end
