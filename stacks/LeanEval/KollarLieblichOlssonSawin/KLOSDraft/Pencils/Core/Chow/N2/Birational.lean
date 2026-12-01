module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Sub

set_option maxSynthPendingDepth 3

/-!
# N2.7: `χ|V : V → X` is birational
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

theorem isIso_residueFieldMap_ιV (y : m.Vs) : IsIso (m.ιV.residueFieldMap y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact Stacks.Chow.bijective_residueFieldMap_of_isClosedImmersion m.ιV y

theorem chi_birational' (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    IsBirational (m.ιV ≫ pullback.fst f m.fam.g) := by
  haveI := hX.charZero
  haveI : IsIntegral m.Vs := inferInstance
  have hcomp : (m.ιV ≫ pullback.fst f m.fam.g) ≫ f = m.ιV ≫ m.gP := by
    rw [Category.assoc, m.fst_comp]
  haveI : LocallyOfFiniteType (m.ιV ≫ m.gP) := inferInstance
  haveI : QuasiCompact (m.ιV ≫ m.gP) := inferInstance
  haveI : IsDominant (m.ιV ≫ pullback.fst f m.fam.g) := by
    refine ⟨?_⟩
    show DenseRange (pullback.fst f m.fam.g ∘ m.ιV)
    rw [DenseRange, Set.range_comp, m.range_ιV]
    exact dense_iff_closure_eq.2 (m.chi_dense hX hdX)
  have hdim : topologicalKrullDim m.Vs = topologicalKrullDim X := by
    rw [m.dim_Vs, (m.dim_V_eq hX hdX).1, m.dim_Z₂_eq_one' hX hdX, hdX, add_comm]
    push_cast; rfl
  have hsurj : ∀ j ∈ m.J', ∃ y : m.Vs, m.ιV y = m.fam.v j := fun j hj => by
    have : m.fam.v j ∈ Set.range m.ιV := m.range_ιV ▸ m.v_mem_V hj
    exact this
  choose! w hw using hsurj
  refine KLOS.Chow.N2.isBirational_of_single_fibres (k := k) (m.ιV ≫ m.gP) f
    (m.ιV ≫ pullback.fst f m.fam.g) hcomp hdim m.J' m.infinite w ?_ ?_
  · intro j hj
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      apply m.ιV_injective
      rw [hw j hj]
      exact m.second_point' hX hdX j hj (m.ιV y) (m.range_ιV ▸ ⟨y, rfl⟩) hy
    · rintro rfl
      show pullback.fst f m.fam.g (m.ιV (w j)) = j.1
      rw [hw j hj, m.fam.fst_v j (m.subset hj)]
  · intro j hj
    have key : ∀ a : fprod f m.fam.g, a = m.ιV (w j) →
        IsIso ((pullback.fst f m.fam.g).residueFieldMap a) →
        IsIso ((pullback.fst f m.fam.g).residueFieldMap (m.ιV (w j))) := by
      rintro a rfl h; exact h
    have h1 := key _ (hw j hj).symm (m.fam.residueField_iso j (m.subset hj))
    have h2 := m.isIso_residueFieldMap_ιV (w j)
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' h1 h2

end KLOS.Chow.MinimalFamily

end
