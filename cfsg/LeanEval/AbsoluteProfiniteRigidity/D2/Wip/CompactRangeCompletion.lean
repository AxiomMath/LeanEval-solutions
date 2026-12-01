module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

@[expose] public section

open CategoryTheory

universe u

namespace Submission.CompactRangeCompletion

noncomputable section

/-- A representation has compact range closure.  For representations into a
nonarchimedean matrix group this is the topological form of boundedness used
in the profinite-completion argument. -/
def HasCompactRangeClosure
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (ρ : G →* H) : Prop :=
  IsCompact (ρ.range.topologicalClosure : Set H)

/-- A homomorphism with compact range closure into a Hausdorff totally
disconnected topological group extends continuously over the profinite
completion.  The proof regards the compact range closure itself as a
profinite group and applies the universal property of completion. -/
theorem exists_continuous_extension_of_hasCompactRangeClosure
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    ∃ ρhat :
        ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →* H,
      Continuous ρhat ∧
        ∀ g : G,
          ρhat (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) = ρ g := by
  let S : Subgroup H := ρ.range.topologicalClosure
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hρ
  let P : ProfiniteGrp := ProfiniteGrp.of S
  let ρK : G →* S := ρ.codRestrict S (fun g ↦
    Subgroup.le_topologicalClosure ρ.range ⟨g, rfl⟩)
  let f : GrpCat.of G ⟶ (forget₂ ProfiniteGrp GrpCat).obj P :=
    GrpCat.ofHom ρK
  let F : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ⟶ P :=
    ProfiniteGrp.ProfiniteCompletion.lift f
  let inclusion : S →* H := S.subtype
  let ρhat : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →* H :=
    inclusion.comp F.hom.toMonoidHom
  refine ⟨ρhat, ?_, ?_⟩
  · exact continuous_subtype_val.comp F.hom.continuous_toFun
  · intro g
    have heta := ProfiniteGrp.ProfiniteCompletion.lift_eta f
    have hg := ConcreteCategory.congr_hom heta g
    exact congrArg Subtype.val hg

/-- Continuous homomorphisms out of a profinite completion are determined by
their restrictions along the dense canonical map. -/
theorem continuous_extension_unique
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [T2Space H]
    {f g : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →* H}
    (hf : Continuous f) (hg : Continuous g)
    (heta : ∀ x : G,
      f (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) x) =
        g (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) x)) :
    f = g := by
  apply MonoidHom.ext
  have hdense : Dense
      (Set.range (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))) :=
    ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)
  have heq : Set.EqOn f g
      (Set.range (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))) := by
    rintro _ ⟨x, rfl⟩
    exact heta x
  have hfun : (f :
      ProfiniteGrp.ProfiniteCompletion.completion (.mk G) → H) = g :=
    Continuous.ext_on hdense hf hg heq
  exact congrFun hfun

/-- Equivalently, a compact-range homomorphism has a unique continuous
extension over the profinite completion. -/
theorem existsUnique_continuous_extension_of_hasCompactRangeClosure
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    ∃! ρhat :
        ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →* H,
      Continuous ρhat ∧
        ∀ g : G,
          ρhat (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) = ρ g := by
  obtain ⟨ρhat, hcontinuous, heta⟩ :=
    exists_continuous_extension_of_hasCompactRangeClosure ρ hρ
  refine ⟨ρhat, ⟨hcontinuous, heta⟩, ?_⟩
  intro σ hσ
  apply continuous_extension_unique hσ.1 hcontinuous
  intro x
  rw [hσ.2 x, heta x]

/-- A fixed choice of the unique continuous extension of a compact-range
homomorphism. -/
noncomputable def continuousExtension
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →* H :=
  Classical.choose
    (exists_continuous_extension_of_hasCompactRangeClosure ρ hρ)

theorem continuous_continuousExtension
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    Continuous (continuousExtension ρ hρ) :=
  (Classical.choose_spec
    (exists_continuous_extension_of_hasCompactRangeClosure ρ hρ)).1

@[simp] theorem continuousExtension_eta
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) (g : G) :
    continuousExtension ρ hρ
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) = ρ g :=
  (Classical.choose_spec
    (exists_continuous_extension_of_hasCompactRangeClosure ρ hρ)).2 g

/-- The range closure of any continuous extension is exactly the range
closure of its restriction along the dense canonical map. -/
theorem rangeClosure_eq_of_continuous_extension
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    (ρ : G →* H)
    (ρhat : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →* H)
    (hcontinuous : Continuous ρhat)
    (heta : ∀ g : G,
      ρhat (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) = ρ g) :
    ρhat.range.topologicalClosure = ρ.range.topologicalClosure := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      have hdense : Dense
          (Set.range (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))) :=
        ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)
      have hx := hcontinuous.range_subset_closure_image_dense hdense
        (Set.mem_range_self x)
      have himage :
          ρhat '' Set.range
              (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G)) ⊆
            (ρ.range : Set H) := by
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, (heta g).symm⟩
      change ρhat x ∈ closure (ρ.range : Set H)
      exact closure_mono himage hx
    · rw [Subgroup.topologicalClosure_coe]
      exact isClosed_closure
  · apply Subgroup.topologicalClosure_mono
    rintro _ ⟨g, rfl⟩
    exact ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g, heta g⟩

/-- Precompose the chosen completion representation with a topological
equivalence of completions. -/
noncomputable def transportedCompletionRepresentation
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    ProfiniteGrp.ProfiniteCompletion.completion (.mk L) →* H :=
  (continuousExtension ρ hρ).comp e.symm.toMulEquiv.toMonoidHom

/-- Restrict the transported completion representation along the canonical
dense map from the competing discrete group. -/
noncomputable def transportedRepresentation
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) : L →* H :=
  (transportedCompletionRepresentation e ρ hρ).comp
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk L)).hom

theorem continuous_transportedCompletionRepresentation
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    Continuous (transportedCompletionRepresentation e ρ hρ) :=
  (continuous_continuousExtension ρ hρ).comp e.symm.continuous

@[simp] theorem transportedCompletionRepresentation_eta
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) (x : L) :
    transportedCompletionRepresentation e ρ hρ
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk L) x) =
      transportedRepresentation e ρ hρ x := rfl

/-- Transport across a completion equivalence preserves the compact range
closure exactly. -/
theorem transportedRepresentation_rangeClosure_eq
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    (transportedRepresentation e ρ hρ).range.topologicalClosure =
      ρ.range.topologicalClosure := by
  let ρhat := continuousExtension ρ hρ
  let σhat := transportedCompletionRepresentation e ρ hρ
  have hσrange : σhat.range = ρhat.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨e x, ?_⟩
      change ρhat (e.symm (e x)) = ρhat x
      rw [e.symm_apply_apply]
  calc
    (transportedRepresentation e ρ hρ).range.topologicalClosure =
        σhat.range.topologicalClosure :=
      (rangeClosure_eq_of_continuous_extension
        (transportedRepresentation e ρ hρ) σhat
        (continuous_transportedCompletionRepresentation e ρ hρ)
        (transportedCompletionRepresentation_eta e ρ hρ)).symm
    _ = ρhat.range.topologicalClosure := congrArg Subgroup.topologicalClosure hσrange
    _ = ρ.range.topologicalClosure :=
      rangeClosure_eq_of_continuous_extension ρ ρhat
        (continuous_continuousExtension ρ hρ)
        (continuousExtension_eta ρ hρ)

theorem transportedRepresentation_hasCompactRangeClosure
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    HasCompactRangeClosure (transportedRepresentation e ρ hρ) := by
  unfold HasCompactRangeClosure
  rw [transportedRepresentation_rangeClosure_eq e ρ hρ]
  exact hρ

/-- The canonical extension of the transported discrete representation is
precisely precomposition of the original extension with the completion
equivalence. -/
theorem continuousExtension_transportedRepresentation
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    continuousExtension (transportedRepresentation e ρ hρ)
        (transportedRepresentation_hasCompactRangeClosure e ρ hρ) =
      transportedCompletionRepresentation e ρ hρ := by
  apply continuous_extension_unique
  · exact continuous_continuousExtension _ _
  · exact continuous_transportedCompletionRepresentation e ρ hρ
  · intro x
    rw [continuousExtension_eta]
    rfl

/-- View the transported representation as taking values in the original
compact range closure. -/
noncomputable def transportedRepresentationToRangeClosure
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    L →* ρ.range.topologicalClosure :=
  (transportedRepresentation e ρ hρ).codRestrict
    ρ.range.topologicalClosure (fun x ↦ by
      rw [← transportedRepresentation_rangeClosure_eq e ρ hρ]
      exact Subgroup.le_topologicalClosure _ ⟨x, rfl⟩)

/-- The transported discrete image is dense in the same compact subgroup as
the original image. -/
theorem denseRange_transportedRepresentationToRangeClosure
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    DenseRange (transportedRepresentationToRangeClosure e ρ hρ) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro y
  rw [closure_subtype]
  have himage :
      Subtype.val '' Set.range
          (transportedRepresentationToRangeClosure e ρ hρ) =
        Set.range (transportedRepresentation e ρ hρ) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨transportedRepresentationToRangeClosure e ρ hρ x,
        ⟨x, rfl⟩, rfl⟩
  rw [himage]
  have hy : (y : H) ∈
      (transportedRepresentation e ρ hρ).range.topologicalClosure := by
    rw [transportedRepresentation_rangeClosure_eq e ρ hρ]
    exact y.property
  change (y : H) ∈ closure (Set.range (transportedRepresentation e ρ hρ))
  rw [← MonoidHom.coe_range, ← Subgroup.topologicalClosure_coe]
  exact hy

/-- Equality of range closures also preserves density in the ambient target. -/
theorem denseRange_transportedRepresentation_iff
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    DenseRange (transportedRepresentation e ρ hρ) ↔ DenseRange ρ := by
  rw [denseRange_iff_closure_range, denseRange_iff_closure_range]
  have hclosure :
      closure (Set.range (transportedRepresentation e ρ hρ)) =
        closure (Set.range ρ) := by
    have h := congrArg (fun S : Subgroup H ↦ (S : Set H))
      (transportedRepresentation_rangeClosure_eq e ρ hρ)
    simpa only [Subgroup.topologicalClosure_coe, MonoidHom.coe_range] using h
  rw [hclosure]

/-- If two homomorphisms have the same range closure, finiteness of one range
forces finiteness of the other. -/
theorem finite_range_of_rangeClosure_eq
    {A B H : Type u}
    [Group A] [Group B] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T1Space H]
    (f : A →* H) (g : B →* H)
    (hclosure : f.range.topologicalClosure = g.range.topologicalClosure)
    (hg : (Set.range g).Finite) : (Set.range f).Finite := by
  have hgcarrier : (g.range : Set H).Finite := by
    simpa only [MonoidHom.coe_range] using hg
  have hgclosure : g.range.topologicalClosure = g.range := by
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe, hgcarrier.isClosed.closure_eq]
  have hle : f.range ≤ g.range := calc
    f.range ≤ f.range.topologicalClosure :=
      Subgroup.le_topologicalClosure f.range
    _ = g.range.topologicalClosure := hclosure
    _ = g.range := hgclosure
  have hfcarrier : (f.range : Set H).Finite := hgcarrier.subset hle
  simpa only [MonoidHom.coe_range] using hfcarrier

/-- In particular, transport across a completion equivalence preserves
whether the discrete representation has infinite image. -/
theorem transportedRepresentation_infinite_range_iff
    {G L H : Type u}
    [Group G] [Group L] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [TotallyDisconnectedSpace H]
    (e : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (.mk L))
    (ρ : G →* H) (hρ : HasCompactRangeClosure ρ) :
    (Set.range (transportedRepresentation e ρ hρ)).Infinite ↔
      (Set.range ρ).Infinite := by
  constructor
  · intro htransported hfinite
    exact htransported
      (finite_range_of_rangeClosure_eq
        (transportedRepresentation e ρ hρ) ρ
        (transportedRepresentation_rangeClosure_eq e ρ hρ) hfinite)
  · intro horiginal hfinite
    exact horiginal
      (finite_range_of_rangeClosure_eq ρ
        (transportedRepresentation e ρ hρ)
        (transportedRepresentation_rangeClosure_eq e ρ hρ).symm hfinite)

/-- Specialization to two-dimensional special-linear representations over
the algebraic closure of `ℚ_[p]`.  Its ultrametric topology is totally
disconnected, so compact range closure is the only boundedness input needed
to extend the representation over the profinite completion. -/
theorem exists_continuous_padicSL2_extension
    {G : Type} [Group G] (p : ℕ) [Fact (Nat.Prime p)]
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) (PadicAlgCl p))
    (hρ : HasCompactRangeClosure ρ) :
    ∃ ρhat : ProfiniteGrp.ProfiniteCompletion.completion (.mk G) →*
        Matrix.SpecialLinearGroup (Fin 2) (PadicAlgCl p),
      Continuous ρhat ∧
        ∀ g : G,
          ρhat (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) g) = ρ g := by
  letI : IsUltrametricDist (PadicAlgCl p) :=
    PadicAlgCl.isUltrametricDist p
  letI : IsTopologicalGroup
      (Matrix.SpecialLinearGroup (Fin 2) (PadicAlgCl p)) :=
    Matrix.SpecialLinearGroup.topologicalGroup
  letI : TotallyDisconnectedSpace (PadicAlgCl p) := inferInstance
  letI : TotallyDisconnectedSpace (Fin 2 → PadicAlgCl p) :=
    Pi.totallyDisconnectedSpace
  letI : TotallyDisconnectedSpace
      (Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) :=
    Pi.totallyDisconnectedSpace
  letI : TotallyDisconnectedSpace
      (Matrix.SpecialLinearGroup (Fin 2) (PadicAlgCl p)) :=
    Subtype.totallyDisconnectedSpace
  exact exists_continuous_extension_of_hasCompactRangeClosure ρ hρ

end

end Submission.CompactRangeCompletion
