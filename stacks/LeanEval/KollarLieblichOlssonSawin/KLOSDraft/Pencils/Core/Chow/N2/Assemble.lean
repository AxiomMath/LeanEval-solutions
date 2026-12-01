module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Curve

set_option maxSynthPendingDepth 3

/-!
# N2.8: assembly into `PencilData`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

theorem z_injOn : Set.InjOn m.fam.z m.J' := by
  intro i hi j hj hij
  have h1 : m.fam.v j ∈ closure {m.fam.v i} := by
    rw [← m.V_inter_fibre hi]
    exact ⟨m.v_mem_V hj, by
      show pullback.snd f m.fam.g (m.fam.v j) = m.fam.z i
      rw [m.fam.snd_v j (m.subset hj), hij]⟩
  have h2 : m.fam.v i ∈ closure {m.fam.v j} := by
    rw [← m.V_inter_fibre hj]
    exact ⟨m.v_mem_V hi, by
      show pullback.snd f m.fam.g (m.fam.v i) = m.fam.z j
      rw [m.fam.snd_v i (m.subset hi), hij]⟩
  have hv : m.fam.v i = m.fam.v j := by
    have := (specializes_iff_mem_closure.2 h1).antisymm (specializes_iff_mem_closure.2 h2)
    exact this.eq
  have := congrArg (pullback.fst f m.fam.g) hv
  rw [m.fam.fst_v i (m.subset hi), m.fam.fst_v j (m.subset hj)] at this
  exact Subtype.ext this

instance : Nonempty m.Vs := by
  obtain ⟨y, _⟩ : m.ξ ∈ Set.range m.ιV := m.range_ιV ▸ m.xi_mem_V
  exact ⟨y⟩

instance : Nonempty m.Cs := ⟨m.π (Classical.arbitrary m.Vs)⟩

/-- The point of `C` over `z j`. -/
def cpt (j : CodimOne X) : m.Cs := Function.invFun m.ιC (m.fam.z j)

/-- The point of `V` over `v j`. -/
def wpt (j : CodimOne X) : m.Vs := Function.invFun m.ιV (m.fam.v j)

theorem ιC_cpt {j : CodimOne X} (hj : j ∈ m.J') : m.ιC (m.cpt j) = m.fam.z j := by
  refine Function.invFun_eq (f := m.ιC) ?_
  have : m.fam.z j ∈ m.Z₂ := by
    rw [← m.fam.snd_v j (m.subset hj), Z₂, ← m.closure_image_snd_V]
    exact subset_closure ⟨_, m.v_mem_V hj, rfl⟩
  rw [← m.range_ιC] at this
  exact this

theorem ιV_wpt {j : CodimOne X} (hj : j ∈ m.J') : m.ιV (m.wpt j) = m.fam.v j := by
  refine Function.invFun_eq (f := m.ιV) ?_
  have := m.v_mem_V hj
  rw [← m.range_ιV] at this
  exact this

instance [IsProper f] : IsDominant m.π := by
  refine ⟨?_⟩
  obtain ⟨y0, hy0⟩ : m.ξ ∈ Set.range m.ιV := m.range_ιV ▸ m.xi_mem_V
  have hemb := m.ιC.isClosedEmbedding.isEmbedding
  have hcl : closure {m.π y0} = Set.univ := by
    rw [hemb.closure_eq_preimage_closure_image]
    ext c
    simp only [Set.image_singleton, Set.mem_preimage, Set.mem_univ, iff_true]
    rw [m.ιC_π, hy0]
    have h : m.ιC c ∈ m.Z₂ := by rw [← m.range_ιC]; exact ⟨c, rfl⟩
    exact h
  have : Dense ({m.π y0} : Set m.Cs) := dense_iff_closure_eq.2 hcl
  exact this.mono (by simp)

theorem exists_pencilData_of_minimal' (hX : NPVar X k f) [IsProper f]
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    ∃ J'' : Set (CodimOne X), J'' ⊆ m.J' ∧ J''.Infinite ∧ Nonempty (PencilData f J'') := by
  haveI := hX.charZero
  haveI : IsIntegral m.Cs := inferInstance
  haveI : LocallyOfFiniteType (m.ιC ≫ m.fam.g) := inferInstance
  haveI : QuasiCompact (m.ιC ≫ m.fam.g) := inferInstance
  have hdimC : topologicalKrullDim m.Cs = 1 := by
    rw [m.dim_Cs, m.dim_Z₂_eq_one' hX hdX]
  have hbad := KLOS.Chow.N2.finite_closedPoints_not_dvr (m.ιC ≫ m.fam.g) hdimC
  let J'' : Set (CodimOne X) := m.J' \ (m.cpt ⁻¹' {c : m.Cs | IsClosed ({c} : Set m.Cs) ∧
    ¬ IsDiscreteValuationRing (m.Cs.presheaf.stalk c)})
  have hcpt_inj : Set.InjOn m.cpt (m.cpt ⁻¹' {c : m.Cs | IsClosed ({c} : Set m.Cs) ∧
      ¬ IsDiscreteValuationRing (m.Cs.presheaf.stalk c)} ∩ m.J') := by
    intro i hi j hj hij
    apply m.z_injOn hi.2 hj.2
    rw [← m.ιC_cpt hi.2, ← m.ιC_cpt hj.2, hij]
  have hfin : (m.cpt ⁻¹' {c : m.Cs | IsClosed ({c} : Set m.Cs) ∧
      ¬ IsDiscreteValuationRing (m.Cs.presheaf.stalk c)} ∩ m.J').Finite := by
    refine Set.Finite.of_finite_image ?_ hcpt_inj
    refine hbad.subset ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hj.1
  have hJ''inf : J''.Infinite := by
    have := m.infinite.diff hfin
    refine this.mono ?_
    rintro j ⟨hj, hjn⟩
    exact ⟨hj, fun h => hjn ⟨h, hj⟩⟩
  refine ⟨J'', fun j hj => hj.1, hJ''inf, ⟨?_⟩⟩
  exact
  { C := m.Cs
    V := m.Vs
    gC := m.ιC ≫ m.fam.g
    π := m.π
    χ := m.ιV ≫ pullback.fst f m.fam.g
    isIntegralC := inferInstance
    isIntegralV := inferInstance
    locallyOfFiniteTypeC := inferInstance
    dim_C := hdimC
    comm := by
      rw [← Category.assoc, m.π_ιC, Category.assoc, Category.assoc, m.fst_comp]
    isProper := inferInstance
    dominant := inferInstance
    birational := m.chi_birational' hX hdX
    c := m.cpt
    w := m.wpt
    dvr := by
      intro j hj
      by_contra hn
      have hcl : IsClosed ({m.cpt j} : Set m.Cs) := by
        have : ({m.cpt j} : Set m.Cs) = m.ιC ⁻¹' {m.fam.z j} := by
          ext c
          simp only [Set.mem_singleton_iff, Set.mem_preimage]
          constructor
          · rintro rfl; exact m.ιC_cpt hj.1
          · intro h; exact m.ιC_injective (h.trans (m.ιC_cpt hj.1).symm)
        rw [this]
        exact (m.fam.isClosed_z j (m.subset hj.1)).preimage m.ιC.continuous
      exact hj.2 ⟨hcl, hn⟩
    chi_w := by
      intro j hj
      show pullback.fst f m.fam.g (m.ιV (m.wpt j)) = j.1
      rw [m.ιV_wpt hj.1, m.fam.fst_v j (m.subset hj.1)]
    pi_w := by
      intro j hj
      apply m.ιC_injective
      rw [m.ιC_π, m.ιV_wpt hj.1, m.fam.snd_v j (m.subset hj.1), m.ιC_cpt hj.1]
    fibre_sub := by
      intro j hj
      rintro _ ⟨y, hy, rfl⟩
      have hyV : m.ιV y ∈ m.V := by
        have : m.ιV y ∈ Set.range m.ιV := ⟨y, rfl⟩
        rwa [m.range_ιV] at this
      have hz : pullback.snd f m.fam.g (m.ιV y) = m.fam.z j := by
        rw [← m.ιC_π, show m.π y = m.cpt j from hy, m.ιC_cpt hj.1]
      have hmem : m.ιV y ∈ closure {m.fam.v j} := by
        rw [← m.V_inter_fibre hj.1]
        exact ⟨hyV, hz⟩
      have := image_closure_subset_closure_image (pullback.fst f m.fam.g).continuous
        (s := {m.fam.v j}) ⟨m.ιV y, hmem, rfl⟩
      simpa [m.fam.fst_v j (m.subset hj.1)] using this }

end KLOS.Chow.MinimalFamily

end
