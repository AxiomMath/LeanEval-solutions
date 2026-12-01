module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Fibre

set_option maxSynthPendingDepth 3

/-!
# Quasi-finiteness from closedness of fibre points (helpers)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Lsim

/-- In a Noetherian quasi-sober space, a closed set all of whose points are closed is finite. -/
theorem finite_of_forall_isClosed_singleton {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] {F : Set X} (hF : IsClosed F) (h : ∀ z ∈ F, IsClosed ({z} : Set X)) :
    F.Finite := by
  obtain ⟨S, hS, hFS⟩ := NoetherianSpace.exists_finset_irreducible (⟨F, hF⟩ : Closeds X)
  have hle : ∀ k ∈ S, (k : Set X) ⊆ F := by
    intro k hk x hx
    have : k ≤ S.sup id := Finset.le_sup (f := id) hk
    have h2 : (S.sup id : Closeds X) = ⟨F, hF⟩ := hFS.symm
    have := this
    rw [h2] at this
    exact this hx
  have hsub : ∀ k ∈ S, (k : Set X).Finite := by
    intro k hk
    obtain ⟨g, hg⟩ := QuasiSober.sober (hS ⟨k, hk⟩) k.isClosed
    have hgk : g ∈ (k : Set X) := hg.mem
    have hgc : IsClosed ({g} : Set X) := h g (hle k hk hgk)
    have : (k : Set X) = {g} := by
      rw [← hg.def]; exact hgc.closure_eq
    rw [this]; exact Set.finite_singleton g
  have key : ∀ T : Finset (Closeds X), (∀ k ∈ T, (k : Set X).Finite) →
      ((T.sup id : Closeds X) : Set X).Finite := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert j T hj ih =>
      intro hT
      rw [Finset.sup_insert, Closeds.coe_sup]
      exact (hT j (Finset.mem_insert_self _ _)).union
        (ih fun k hk => hT k (Finset.mem_insert_of_mem hk))
  have h2 : (S.sup id : Closeds X) = ⟨F, hF⟩ := hFS.symm
  have := key S hsub
  rw [h2] at this
  exact this

theorem locallyQuasiFinite_of_closed_fibres {X Y : Scheme.{u}} [NoetherianSpace X]
    [JacobsonSpace X] (p : X ⟶ Y) [LocallyOfFiniteType p] [IsProper p]
    (hfib : ∀ x : X, IsClosed ({x} : Set X) → ∀ z : X, p.base z = p.base x →
      IsClosed ({z} : Set X)) : LocallyQuasiFinite p := by
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff p]
  by_contra hne
  have hK : ((p.quasiFiniteLocus : Set X)ᶜ).Nonempty :=
    Set.nonempty_compl.2 fun h => hne (TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_top.symm))
  obtain ⟨c, hcK, hcc⟩ := nonempty_inter_closedPoints hK
    (p.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed)
  have hcc' : IsClosed ({c} : Set X) := mem_closedPoints_iff.1 hcc
  apply hcK
  show c ∈ p.quasiFiniteLocus
  rw [Scheme.Hom.mem_quasiFiniteLocus, Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber,
    ← (p.fiberHomeo (p c)).isOpen_image]
  simp only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply]
  have hclosed : IsClosed (p.base '' {c}) := p.isClosedMap _ hcc'
  rw [Set.image_singleton] at hclosed
  set F : Set X := p.base ⁻¹' {p.base c} with hFdef
  have hFc : IsClosed F := hclosed.preimage p.base.hom.continuous
  have hFfin : F.Finite :=
    finite_of_forall_isClosed_singleton hFc (fun z hz => hfib c hcc' z hz)
  haveI : Finite F := hFfin.to_subtype
  haveI : T1Space F := ⟨fun z => by
    rw [isClosed_induced_iff]
    exact ⟨{z.1}, hfib c hcc' z.1 z.2, by
      ext w
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
      exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩⟩⟩
  haveI : DiscreteTopology F := Finite.instDiscreteTopology
  exact isOpen_discrete _

end KLOS.Lsim

end
