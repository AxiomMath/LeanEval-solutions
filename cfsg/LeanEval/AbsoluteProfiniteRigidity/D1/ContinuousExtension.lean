module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs

/-!
# D1 node EXT: continuous extension of representations into `PSL(2, A)` (BMRS Lemma 4.3)

For a profinite coefficient ring `A`, `PSL(2, A)` is a profinite group, so every
representation `G → PSL(2, A)` extends uniquely to a continuous representation of `Ĝ`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix

variable (A : Type) [CommRing A] [TopologicalSpace A] [ProfDomain A]

/-- The matrix-entries coercion `SL2 A → Matrix (Fin 2) (Fin 2) A` is continuous. -/
theorem continuous_coe_SL2 : Continuous (fun M : SL2 A => (M : Matrix (Fin 2) (Fin 2) A)) :=
  continuous_induced_dom

/-- `SL2 A` is a topological group. -/
theorem isTopologicalGroup_SL2 : IsTopologicalGroup (SL2 A) := by
  haveI := ProfDomain.topRing (A := A)
  have hc := continuous_coe_SL2 A
  exact
    { continuous_mul := continuous_induced_rng.2 (by
        have := Continuous.matrix_mul (hc.comp continuous_fst) (hc.comp continuous_snd)
        simpa [Function.comp_def] using this)
      continuous_inv := continuous_induced_rng.2 (by
        have := (hc.matrix_adjugate)
        simpa [Function.comp_def, SpecialLinearGroup.coe_inv] using this) }

/-- The matrix coercion is a closed embedding of `SL2 A` into matrices. -/
theorem isClosedEmbedding_SL2 : Topology.IsClosedEmbedding
    (fun M : SL2 A => (M : Matrix (Fin 2) (Fin 2) A)) := by
  haveI := ProfDomain.topRing (A := A)
  haveI := ProfDomain.t2 (A := A)
  refine ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, ?_⟩
  have : Set.range (fun M : SL2 A => (M : Matrix (Fin 2) (Fin 2) A)) =
      {M | M.det = 1} := by
    ext M
    exact ⟨fun ⟨g, hg⟩ => hg ▸ g.2, fun h => ⟨⟨M, h⟩, rfl⟩⟩
  rw [this]
  exact isClosed_eq (continuous_id.matrix_det) continuous_const

/-- `SL2 A` is compact. -/
theorem compactSpace_SL2 : CompactSpace (SL2 A) := by
  haveI := ProfDomain.compact (A := A)
  haveI := ProfDomain.t2 (A := A)
  haveI : CompactSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → A))
  exact (isClosedEmbedding_SL2 A).compactSpace

/-- `SL2 A` is Hausdorff. -/
theorem t2Space_SL2 : T2Space (SL2 A) := by
  haveI := ProfDomain.t2 (A := A)
  exact (isClosedEmbedding_SL2 A).isEmbedding.t2Space

/-- `SL2 A` is totally disconnected. -/
theorem totallyDisconnectedSpace_SL2 : TotallyDisconnectedSpace (SL2 A) := by
  haveI := ProfDomain.totDisc (A := A)
  haveI : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → A))
  refine ⟨fun s _ hs => ?_⟩
  have := (isTotallyDisconnected_of_totallyDisconnectedSpace
    (Set.univ : Set (Matrix (Fin 2) (Fin 2) A))) _ (Set.subset_univ _)
    (hs.image _ (continuous_coe_SL2 A).continuousOn)
  exact fun x hx y hy => Subtype.ext (this ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

/-- `PSL(2, A)` (quotient topology) is a topological group. -/
theorem isTopologicalGroup_PSL2 : IsTopologicalGroup (PSL2 A) := by
  haveI := isTopologicalGroup_SL2 A
  infer_instance

/-- The center of `SL2 A` is closed. -/
theorem isClosed_center_SL2 : IsClosed (Subgroup.center (SL2 A) : Set (SL2 A)) := by
  haveI := isTopologicalGroup_SL2 A
  haveI := t2Space_SL2 A
  have : (Subgroup.center (SL2 A) : Set (SL2 A)) = ⋂ h : SL2 A, {g | g * h = h * g} := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun H h => (H h).symm, fun H h => (H h).symm⟩
  rw [this]
  exact isClosed_iInter fun h => isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id)

/-- `PSL2 A` is Hausdorff. -/
theorem t2Space_PSL2 : T2Space (PSL2 A) := by
  haveI := isTopologicalGroup_SL2 A
  haveI := t2Space_SL2 A
  haveI : IsClosed (Subgroup.center (SL2 A) : Set (SL2 A)) := isClosed_center_SL2 A
  infer_instance

/-- `PSL2 A` is compact. -/
theorem compactSpace_PSL2 : CompactSpace (PSL2 A) := by
  haveI := compactSpace_SL2 A
  infer_instance

/-- `PSL2 A` is totally disconnected. -/
theorem totallyDisconnectedSpace_PSL2 : TotallyDisconnectedSpace (PSL2 A) := by
  haveI := isTopologicalGroup_SL2 A
  haveI := t2Space_SL2 A
  haveI := compactSpace_SL2 A
  haveI := totallyDisconnectedSpace_SL2 A
  haveI := t2Space_PSL2 A
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro x
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨a, rfl⟩ := PSL2.proj_surjective x
  have hopen : IsOpen ((PSL2.proj : SL2 A →* PSL2 A) ⁻¹' {y}ᶜ) :=
    (isClosed_singleton.isOpen_compl).preimage (continuous_quotient_mk')
  have hmem : a ∈ (PSL2.proj : SL2 A →* PSL2 A) ⁻¹' {y}ᶜ := fun h => hne h.symm
  obtain ⟨V, hV, haV, hVsub⟩ := (isTopologicalBasis_isClopen (X := SL2 A)).exists_subset_of_mem_open hmem hopen
  have hclopen : IsClopen ((PSL2.proj : SL2 A →* PSL2 A) '' V) := by
    refine ⟨?_, ?_⟩
    · exact (hV.isClosed.isCompact.image continuous_quotient_mk').isClosed
    · exact QuotientGroup.isOpenMap_coe V hV.isOpen
  have := hclopen.connectedComponent_subset ⟨a, haV, rfl⟩ hy
  obtain ⟨v, hv, hvy⟩ := this
  exact hVsub hv hvy

/-- The canonical square is continuous. -/
theorem continuous_sq : Continuous (PSL2.sq : PSL2 A → SL2 A) := by
  haveI := isTopologicalGroup_SL2 A
  refine (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel (Subgroup.center (SL2 A)))).continuous_iff.2 ?_
  have : (PSL2.sq : PSL2 A → SL2 A) ∘ (PSL2.proj : SL2 A →* PSL2 A) = fun M => M ^ 2 := rfl
  simp only [PSL2.proj, QuotientGroup.mk'] at this ⊢
  exact this ▸ (continuous_id.pow 2)

/-- The trace invariant is continuous. -/
theorem continuous_sqTr_ofFn (n : ℕ) :
    Continuous (fun g : Fin n → PSL2 A => PSL2.sqTr (List.ofFn g)) := by
  haveI := ProfDomain.topRing (A := A)
  haveI := isTopologicalGroup_SL2 A
  have key : ∀ n : ℕ, Continuous (fun g : Fin n → PSL2 A => ((List.ofFn g).map PSL2.sq).prod) := by
    intro n
    induction n with
    | zero => simpa using continuous_const
    | succ n ih =>
      simp only [List.ofFn_succ, List.map_cons, List.prod_cons]
      exact ((continuous_sq A).comp (continuous_apply 0)).mul
        (ih.comp (continuous_pi fun i => continuous_apply i.succ))
  exact (continuous_id.matrix_trace).comp ((continuous_coe_SL2 A).comp (key n))

/-- BMRS Lemma 4.3: every representation into `PSL(2, A)` extends continuously to the
profinite completion. -/
theorem exists_continuous_extension (G : Type) [Group G] (f : G →* PSL2 A) :
    ∃ F : profiniteCompletion G →* PSL2 A, Continuous F ∧ F.comp (ι G) = f := by
  haveI := isTopologicalGroup_PSL2 A
  haveI := t2Space_PSL2 A
  haveI := compactSpace_PSL2 A
  haveI := totallyDisconnectedSpace_PSL2 A
  let P : ProfiniteGrp := ProfiniteGrp.of (PSL2 A)
  let g : GrpCat.of G ⟶ ↧↑P.toProfinite.toTop := GrpCat.ofHom f
  have h := ProfiniteGrp.ProfiniteCompletion.lift_eta g
  refine ⟨(ProfiniteGrp.ProfiniteCompletion.lift g).hom.toMonoidHom,
    (ProfiniteGrp.ProfiniteCompletion.lift g).hom.continuous, ?_⟩
  ext x
  exact congrArg (fun k => k.hom x) h

/-- Uniqueness of continuous extensions (density of `ι G`). -/
theorem continuous_extension_unique (G : Type) [Group G] (F F' : profiniteCompletion G →* PSL2 A)
    (hF : Continuous F) (hF' : Continuous F') (h : F.comp (ι G) = F'.comp (ι G)) : F = F' := by
  haveI := t2Space_PSL2 A
  ext y
  exact congrFun (Continuous.ext_on (dense_ι G) hF hF'
    (by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x)) y

/-- The continuous extension `Γ̂ → PSL(2, A)` of `PSL2.map σ : Γ → PSL(2, A)`. -/
noncomputable def rhoHat (σ : 𝓞 →+* A) : profiniteCompletion Γ →* PSL2 A :=
  (exists_continuous_extension A Γ (PSL2.map σ)).choose

/-- `rhoHat A σ` is continuous. -/
theorem rhoHat_continuous (σ : 𝓞 →+* A) : Continuous (rhoHat A σ) :=
  (exists_continuous_extension A Γ (PSL2.map σ)).choose_spec.1

/-- `rhoHat A σ` extends `PSL2.map σ` along `ι : Γ → Γ̂`. -/
theorem rhoHat_comp (σ : 𝓞 →+* A) : (rhoHat A σ).comp (ι Γ) = PSL2.map σ :=
  (exists_continuous_extension A Γ (PSL2.map σ)).choose_spec.2

/-- The representation `Δ → Δ̂ ≅ Γ̂ → PSL(2, A)`. -/
noncomputable def Psi {Δ : Type} [Group Δ] (e : profiniteCompletion Δ ≃ₜ* profiniteCompletion Γ)
    (σ : 𝓞 →+* A) : Δ →* PSL2 A :=
  (rhoHat A σ).comp (e.toMulEquiv.toMonoidHom.comp (ι Δ))

end AbsoluteProfiniteRigidity.Submission.D1
