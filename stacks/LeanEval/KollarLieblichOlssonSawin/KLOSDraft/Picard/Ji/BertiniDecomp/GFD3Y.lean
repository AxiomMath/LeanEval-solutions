module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.SectionLift
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFD3YCompat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Restrict
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeEffectiveCartierDivisorDimension

set_option maxSynthPendingDepth 3

/-!
# The graph family `Y ⟶ 𝔸(V^{m+1}) ×ₖ ℙᵐ` (construction)

Definitions for `GFD3.exists_graphY_aux`: the ambient scheme `W = X ×ₖ (𝔸(V^{m+1}) ×ₖ ℙᵐ)`,
the universal tuple of sections `τᵢ` of `p₁^* L` on `W`, the closed set `Z ⊂ W` of points
where `τ(w) ∝ b(w)` (`B(τ_univ) ∪ graph of the universal graph map`), and `graphY` its reduced closed subscheme.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample KLOS.Bertini KLOS.Ji CategoryTheory.Limits
  KLOS.Lsim.Avoid KLOS.Bertini.Tuple.Family

universe u

namespace KLOS.Ji.GFD3

section FibreBase

open AlgebraicGeometry

/-- In a Jacobson space, a point of a finite closed set is a closed point. -/
theorem isClosed_singleton_of_mem_finite_closed' {Z : Type*} [TopologicalSpace Z]
    [JacobsonSpace Z] {B : Set Z} (hBc : IsClosed B) (hB : B.Finite) {z : Z} (hz : z ∈ B) :
    IsClosed ({z} : Set Z) := by
  have hsub : closure ({z} : Set Z) ∩ closedPoints Z ⊆ B := fun x hx =>
    closure_minimal (Set.singleton_subset_iff.mpr hz) hBc hx.1
  have hfc : IsClosed (closure ({z} : Set Z) ∩ closedPoints Z) := by
    have : closure ({z} : Set Z) ∩ closedPoints Z =
        ⋃ x ∈ closure ({z} : Set Z) ∩ closedPoints Z, ({x} : Set Z) :=
      (Set.biUnion_of_singleton _).symm
    rw [this]
    exact (hB.subset hsub).isClosed_biUnion fun x hx => hx.2
  have h := JacobsonSpace.closure_inter_closedPoints
    (isClosed_closure : IsClosed (closure ({z} : Set Z)))
  rw [hfc.closure_eq] at h
  have hb' : z ∈ closure ({z} : Set Z) ∩ closedPoints Z := by
    rw [h]; exact subset_closure rfl
  exact hb'.2

/-- Over a closed point `x` of a `k`-scheme of finite type, the points of `X ×ₖ B'` lying over
`x` and a given point `s` of `B'` form a finite set, in which specialisations are trivial. -/
theorem finite_discrete_pullback_fibre {X B' : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : B' ⟶ Spec (.of k))
    {x : X} (hx : IsClosed ({x} : Set X)) (s : B') :
    {w : (pullback f g : Scheme.{u}) | pullback.fst f g w = x ∧ pullback.snd f g w = s}.Finite ∧
    ∀ w w' : (pullback f g : Scheme.{u}), pullback.fst f g w = x → pullback.snd f g w = s →
      pullback.fst f g w' = x → pullback.snd f g w' = s → w ⤳ w' → w' = w := by
  haveI : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  haveI : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := inferInstance
  haveI : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hL : IsPullback ((pullback.fst f g).fiberι x)
      ((pullback.fst f g).fiberToSpecResidueField x) (pullback.fst f g)
      (X.fromSpecResidueField x) := IsPullback.of_hasPullback _ _
  have hR : IsPullback (pullback.snd f g) (pullback.fst f g) g f :=
    (IsPullback.of_hasPullback f g).flip
  have hP := hL.paste_horiz hR
  haveI : IsFinite ((pullback.fst f g).fiberι x ≫ pullback.snd f g) :=
    MorphismProperty.of_isPullback hP.flip inferInstance
  set T := (pullback.fst f g).fiberι x ≫ pullback.snd f g with hT
  have hrange : ∀ w : (pullback f g : Scheme.{u}), pullback.fst f g w = x → ∃ z, (pullback.fst f g).fiberι x z = w := by
    intro w hw
    have : w ∈ Set.range ((pullback.fst f g).fiberι x) := by
      rw [Scheme.Hom.range_fiberι]; exact hw
    exact this
  refine ⟨?_, ?_⟩
  · refine ((T.finite_preimage_singleton s).image ((pullback.fst f g).fiberι x)).subset ?_
    rintro w ⟨hw1, hw2⟩
    obtain ⟨z, rfl⟩ := hrange w hw1
    exact ⟨z, by simpa [hT] using hw2, rfl⟩
  · intro w w' hw1 hw2 hw1' hw2' hsp
    obtain ⟨z, rfl⟩ := hrange w hw1
    obtain ⟨z', rfl⟩ := hrange w' hw1'
    have hz : z ⤳ z' := ((pullback.fst f g).fiberι x).isEmbedding.isInducing.specializes_iff.mp hsp
    have hD := T.isDiscrete_preimage_singleton s
    have h1 : z ∈ T ⁻¹' {s} := by simpa [hT] using hw2
    have h2 : z' ∈ T ⁻¹' {s} := by simpa [hT] using hw2'
    have hz' : (⟨z, h1⟩ : T ⁻¹' {s}) ⤳ ⟨z', h2⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp hz
    haveI : DiscreteTopology (T ⁻¹' {s}) := hD.to_subtype
    have := hz'.eq
    simp only [Subtype.mk.injEq] at this
    rw [this]


/-- Finite, `T₁`-ness for a set of points of a closed-immersion image over finitely many closed points. -/
theorem finite_dim_le_zero_of_fibre {Y X B' : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (g : B' ⟶ Spec (.of k))
    (ι : Y ⟶ pullback f g) (hι : Function.Injective ι) (B : Set X) (hBc : IsClosed B)
    (hB : B.Finite) (s : B') (P : Set Y)
    (hP : ∀ y ∈ P, pullback.fst f g (ι y) ∈ B ∧ pullback.snd f g (ι y) = s) :
    P.Finite ∧ topologicalKrullDim P ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hBcl : ∀ x ∈ B, IsClosed ({x} : Set X) := fun x hx =>
    isClosed_singleton_of_mem_finite_closed' hBc hB hx
  have hS := fun x (hx : x ∈ B) => finite_discrete_pullback_fibre f g (hBcl x hx) s
  have hfin : P.Finite := by
    have hF : (⋃ x ∈ B, {w : (pullback f g : Scheme.{u}) | pullback.fst f g w = x ∧ pullback.snd f g w = s}).Finite :=
      hB.biUnion fun x hx => (hS x hx).1
    refine (hF.preimage hι.injOn).subset ?_
    intro y hy
    obtain ⟨h1, h2⟩ := hP y hy
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨_, h1, rfl, h2⟩
  haveI : Finite P := hfin.to_subtype
  haveI : T1Space P := by
    rw [t1Space_iff_specializes_imp_eq]
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hsp
    have hsp' : y ⤳ y' := Topology.IsInducing.subtypeVal.specializes_iff.mpr hsp
    obtain ⟨h1, h2⟩ := hP y hy
    obtain ⟨h1', h2'⟩ := hP y' hy'
    have hx : pullback.fst f g (ι y) ⤳ pullback.fst f g (ι y') :=
      hsp'.map ((pullback.fst f g).continuous.comp ι.continuous)
    have hxx : pullback.fst f g (ι y') = pullback.fst f g (ι y) :=
      hx.mem_closed (hBcl _ h1) rfl
    have hw : ι y' = ι y :=
      (hS _ h1).2 _ _ rfl h2 hxx h2' (hsp'.map ι.continuous)
    exact Subtype.ext (hι hw).symm
  exact ⟨hfin, by simpa using topologicalKrullDim_zero_of_discreteTopology P⟩

end FibreBase


variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L] {m : ℕ}
/-- The fibre over `b` of `φ_U : X ∖ B ⟶ ℙᵐ` defined by sections `σ` (as a subset of `X`). -/
def gfib (σ : Fin (m + 1) → Γ(L, ⊤)) (b : projectiveSpaceOver m (Spec (.of k))) : Set X :=
  {x | ∃ hx : x ∈ baseFreeOpen σ, graphMap σ f ⟨x, hx⟩ = b}

section Base

variable (f L) (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m)

/-- The tuple space `𝔸(V^{m+1})`. -/
abbrev TS : Scheme.{u} := ParamSpace f (Lc L (m + 1)) (Vc f L V (m + 1))

/-- `ℙᵐ_k`. -/
abbrev PS : Scheme.{u} := projectiveSpaceOver m (Spec (.of k))

/-- The base `S = 𝔸(V^{m+1}) ×ₖ ℙᵐ` of the graph family. -/
abbrev BaseS : Scheme.{u} :=
  pullback (𝔸(Idx f (Lc L (m + 1)) (Vc f L V (m + 1)); Spec (.of k)) ↘ Spec (.of k))
    (PS (k := k) m ↘ Spec (.of k))

/-- The projection `S ⟶ 𝔸(V^{m+1})`. -/
abbrev baseQ : BaseS f L m V ⟶ TS f L m V := pullback.fst _ _

instance : UniversallyClosed (baseQ f L m V) := by
  haveI : IsProper (PS (k := k) m ↘ Spec (.of k)) := inferInstance
  unfold baseQ BaseS
  infer_instance

/-- The section `ℙᵐ ⟶ S` over the `k`-point of `τ`. -/
def baseJ (τ : Fin (m + 1) → V) : PS (k := k) m ⟶ BaseS f L m V :=
  pullback.lift ((PS (k := k) m ↘ Spec (.of k)) ≫
      tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ) (𝟙 _)
    (by rw [Category.assoc, tuplePoint_over, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem baseJ_snd (τ : Fin (m + 1) → V) : baseJ f L m V τ ≫ pullback.snd _ _ = 𝟙 _ := by
  unfold baseJ; rw [pullback.lift_snd]

@[reassoc (attr := simp)]
theorem baseJ_fst (τ : Fin (m + 1) → V) : baseJ f L m V τ ≫ pullback.fst _ _ =
    (PS (k := k) m ↘ Spec (.of k)) ≫
      tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ := by
  unfold baseJ; rw [pullback.lift_fst]

theorem isPullback_baseJ (τ : Fin (m + 1) → V) :
    IsPullback (baseJ f L m V τ) (PS (k := k) m ↘ Spec (.of k)) (baseQ f L m V)
      (tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ) := by
  have h' : IsPullback (pullback.snd (𝔸(Idx f (Lc L (m + 1)) (Vc f L V (m + 1)); Spec (.of k)) ↘ Spec (.of k))
      (PS (k := k) m ↘ Spec (.of k))) (baseQ f L m V) (PS (k := k) m ↘ Spec (.of k))
      (𝔸(Idx f (Lc L (m + 1)) (Vc f L V (m + 1)); Spec (.of k)) ↘ Spec (.of k)) :=
    (IsPullback.of_hasPullback _ _).flip
  refine IsPullback.of_right (h₁₁ := baseJ f L m V τ) (h₁₂ := pullback.snd _ _)
    (h₂₁ := tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ)
    (h₂₂ := 𝔸(Idx f (Lc L (m + 1)) (Vc f L V (m + 1)); Spec (.of k)) ↘ Spec (.of k)) ?_ ?_ h'
  · rw [baseJ_snd, tuplePoint_over]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · rw [baseJ_fst]

theorem baseJ_surj (τ : Fin (m + 1) → V) (s : BaseS f L m V) (p : Spec (.of k))
    (hs : baseQ f L m V s = tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ p) :
    ∃ b, baseJ f L m V τ b = s := by
  have h := isPullback_baseJ f L m V τ
  have h2 : s ∈ Set.range (pullback.fst (baseQ f L m V)
      (tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ)) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨p, hs.symm⟩
  obtain ⟨z, hz⟩ := h2
  refine ⟨h.isoPullback.inv z, ?_⟩
  have e := congrArg (fun φ => φ (h.isoPullback.inv z)) h.isoPullback_hom_fst
  have e2 : h.isoPullback.hom (h.isoPullback.inv z) = z := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  simp only [Scheme.Hom.comp_apply, e2] at e
  exact e.symm.trans hz

end Base

section Graph

variable (f L) (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m)

/-- The structure map `BaseS ⟶ Spec k`. -/
abbrev baseOver : BaseS f L m V ⟶ Spec (.of k) :=
  pullback.snd _ _ ≫ (PS (k := k) m ↘ Spec (.of k))

/-- The ambient scheme `W = X ×ₖ (𝔸(V^{m+1}) ×ₖ ℙᵐ)`. -/
abbrev WS : Scheme.{u} := pullback f (baseOver f L m V)

/-- The projection `W ⟶ X`. -/
abbrev wP1 : WS f L m V ⟶ X := pullback.fst _ _

/-- The projection `W ⟶ BaseS`. -/
abbrev wP2 : WS f L m V ⟶ BaseS f L m V := pullback.snd _ _

/-- The pullback `p₁^* L` of `L` to `W`. -/
abbrev wL : (WS f L m V).Modules := (Scheme.Modules.pullback (wP1 f L m V)).obj L

/-- The `i`-th **universal section** `τᵢ = Σⱼ xᵢⱼ · p₁^*(sⱼ)` of `p₁^* L` on `W`, where `sⱼ` is the
basis of `V` and `xᵢⱼ` the coordinates of the tuple space `𝔸(V^{m+1})`. -/
def wTau (i : Fin (m + 1)) : Γ(wL f L m V, ⊤) :=
  ∑ j : (familyOf f V).basisIndex,
    ((wP2 f L m V ≫ baseQ f L m V).appTop
      (AffineSpace.coord (Spec (.of k)) (⟨i, j⟩ : Idx f (Lc L (m + 1)) (Vc f L V (m + 1))))) •
      pullbackGlobalSections (wP1 f L m V) L (sec ((familyOf f V).basis j.down))

/-- The universal base-point-free open `W ∖ B(τ_univ)`. -/
abbrev wU : (WS f L m V).Opens := baseFreeOpen (fun i => wTau f L m V i)

/-- The universal graph map `φ : W ∖ B(τ_univ) ⟶ ℙᵐ`. -/
def wGraphMap : (wU f L m V : Scheme.{u}) ⟶ PS (k := k) m :=
  graphMap (fun i => wTau f L m V i) (wP1 f L m V ≫ f)

/-- The projection `W ⟶ ℙᵐ`. -/
abbrev wPS : WS f L m V ⟶ PS (k := k) m := wP2 f L m V ≫ pullback.snd _ _

instance : IsSeparated (terminal.from (PS (k := k) m)) := by
  have : (PS (k := k) m ↘ Spec (.of k)) ≫ terminal.from (Spec (.of k)) = terminal.from _ :=
    Subsingleton.elim _ _
  rw [← this]
  infer_instance

/-- The set of points of `W ∖ B(τ_univ)` where `φ` and the projection to `ℙᵐ` agree
(scheme-theoretically: the image of the equalizer, a closed immersion into `W ∖ B`). -/
def graphZU : Set (wU f L m V : Scheme.{u}) :=
  Set.range (pullback.fst
    (pullback.lift (wGraphMap f L m V) ((wU f L m V).ι ≫ wPS f L m V) (Subsingleton.elim _ _) :
      (wU f L m V : Scheme.{u}) ⟶ pullback (terminal.from (PS (k := k) m)) (terminal.from (PS (k := k) m)))
    (pullback.diagonal (terminal.from (PS (k := k) m))))

theorem isClosed_graphZU : IsClosed (graphZU f L m V) := by
  haveI : IsClosedImmersion (pullback.diagonal (terminal.from (PS (k := k) m))) := inferInstance
  exact (Scheme.Hom.isClosedEmbedding _).isClosed_range


/-- The closed set `Z ⊂ W` of points `w` with `τ(w) ∝ b(w)`: the universal base locus together
with the (closed) graph of the universal graph map over `W ∖ B`. -/
def graphZ : Set (WS f L m V) :=
  baseLocus (fun i => wTau f L m V i) ∪ (wU f L m V).ι '' graphZU f L m V

theorem isClosed_graphZ : IsClosed (graphZ f L m V) := by
  rw [← isOpen_compl_iff]
  have : (graphZ f L m V)ᶜ = (wU f L m V).ι '' (graphZU f L m V)ᶜ := by
    ext x
    simp only [graphZ, Set.mem_compl_iff, Set.mem_union, Set.mem_image, not_or, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x ∈ wU f L m V := h1
      exact ⟨⟨x, hx⟩, fun h => h2 _ h rfl, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, fun z hz hzy => hy (by rwa [← Subtype.ext hzy])⟩
  rw [this]
  exact (wU f L m V).isOpenEmbedding.isOpenMap _ (isClosed_graphZU f L m V).isOpen_compl

/-- The ideal sheaf of `Y`. -/
def graphI : (WS f L m V).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨graphZ f L m V, isClosed_graphZ f L m V⟩

/-- **The graph family** `Y`: the reduced closed subscheme of `W = X ×ₖ BaseS` with underlying
set `Z = {(x, τ, b) : τ(x) ∝ b}`. -/
abbrev graphY : Scheme.{u} := (graphI f L m V).subscheme

/-- The closed immersion `Y ⟶ W`. -/
abbrev graphι : graphY f L m V ⟶ WS f L m V := (graphI f L m V).subschemeι

/-- The projection `π : Y ⟶ BaseS`. -/
def graphπ : graphY f L m V ⟶ BaseS f L m V := graphι f L m V ≫ wP2 f L m V


instance [IsProper f] : IsProper (wP2 f L m V) := inferInstance

/-- `π : Y ⟶ BaseS` is universally closed (closed immersion into `X ×ₖ BaseS`, `X` proper). -/
theorem universallyClosed_graphπ [IsProper f] : UniversallyClosed (graphπ f L m V) := by
  unfold graphπ; infer_instance

/-- `π : Y ⟶ BaseS` is locally of finite type. -/
theorem locallyOfFiniteType_graphπ [IsProper f] : LocallyOfFiniteType (graphπ f L m V) := by
  unfold graphπ; infer_instance


/-- The closed subset of `Y` lying over the base locus `B(τ) ⊂ X`. -/
def graphB (τ : Fin (m + 1) → V) : Set (graphY f L m V) :=
  (graphι f L m V ≫ wP1 f L m V) ⁻¹' baseLocus (fun i => sec (τ i))

theorem isClosed_graphB (τ : Fin (m + 1) → V) : IsClosed (graphB f L m V τ) :=
  (isClosed_baseLocus _).preimage (graphι f L m V ≫ wP1 f L m V).continuous

/-- The part of the fibre of `π` over `s` lying over `U = X ∖ B(τ)`. -/
def fibA (τ : Fin (m + 1) → V) (s : BaseS f L m V) : Set (graphY f L m V) :=
  graphπ f L m V ⁻¹' {s} \ graphB f L m V τ

/-- The part of the fibre of `π` over `s` lying over `B(τ)`. -/
def fibB (τ : Fin (m + 1) → V) (s : BaseS f L m V) : Set (graphY f L m V) :=
  graphπ f L m V ⁻¹' {s} ∩ graphB f L m V τ

/-- The equalizer of `wGraphMap` and the projection to `ℙᵐ`, as a pair map to `ℙᵐ ×ₜ ℙᵐ`. -/
def graphΛ : (wU f L m V : Scheme.{u}) ⟶
    pullback (terminal.from (PS (k := k) m)) (terminal.from (PS (k := k) m)) :=
  pullback.lift (wGraphMap f L m V) ((wU f L m V).ι ≫ wPS f L m V) (Subsingleton.elim _ _)

@[simp] theorem graphΛ_fst : graphΛ f L m V ≫ pullback.fst _ _ = wGraphMap f L m V :=
  pullback.lift_fst _ _ _

@[simp] theorem graphΛ_snd : graphΛ f L m V ≫ pullback.snd _ _ = (wU f L m V).ι ≫ wPS f L m V :=
  pullback.lift_snd _ _ _

theorem graphZU_eq : graphZU f L m V =
    Set.range (pullback.fst (graphΛ f L m V) (pullback.diagonal (terminal.from (PS (k := k) m)))) :=
  rfl

theorem graphΛ_equalizer :
    pullback.fst (graphΛ f L m V) (pullback.diagonal (terminal.from (PS (k := k) m))) ≫
        wGraphMap f L m V =
      pullback.fst (graphΛ f L m V) (pullback.diagonal (terminal.from (PS (k := k) m))) ≫
        (wU f L m V).ι ≫ wPS f L m V := by
  have h := pullback.condition (f := graphΛ f L m V)
    (g := pullback.diagonal (terminal.from (PS (k := k) m)))
  have e1 := congrArg (fun t => t ≫ pullback.fst _ _) h
  have e2 := congrArg (fun t => t ≫ pullback.snd _ _) h
  simp only [Category.assoc, graphΛ_fst, graphΛ_snd, pullback.diagonal_fst,
    pullback.diagonal_snd, Category.comp_id] at e1 e2
  rw [e1, e2]

section Fibre

variable (τ : Fin (m + 1) → V)

theorem graphMap_over : graphMap (fun i => sec (τ i)) f ≫ (PS (k := k) m ↘ Spec (.of k)) =
    (baseFreeOpen (fun i => sec (τ i))).ι ≫ f :=
  Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _

/-- The section `U_τ ⟶ W`, `x ↦ (x, τ, φ_τ(x))`. -/
def graphΞ : (baseFreeOpen (fun i => sec (τ i)) : Scheme.{u}) ⟶ WS f L m V :=
  pullback.lift (baseFreeOpen (fun i => sec (τ i))).ι
    (graphMap (fun i => sec (τ i)) f ≫ baseJ f L m V τ) (by
      simp only [Category.assoc, baseOver, baseJ_snd_assoc, graphMap_over])

@[simp] theorem graphΞ_fst : graphΞ f L m V τ ≫ wP1 f L m V =
    (baseFreeOpen (fun i => sec (τ i))).ι := pullback.lift_fst _ _ _

@[simp] theorem graphΞ_snd : graphΞ f L m V τ ≫ wP2 f L m V =
    graphMap (fun i => sec (τ i)) f ≫ baseJ f L m V τ := pullback.lift_snd _ _ _

/-- A morphism from a reduced scheme to `W` landing over the section `baseJ τ`
lies over the `k`-point `τ` of the tuple space. -/
theorem comp_wP2_baseQ_of_reduced {T : Scheme.{u}} [IsReduced T] (g : T ⟶ WS f L m V)
    (hg : ∀ t, wP2 f L m V (g t) ∈ Set.range (baseJ f L m V τ)) :
    g ≫ wP2 f L m V ≫ baseQ f L m V =
      (g ≫ wP1 f L m V ≫ f) ≫ tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ := by
  have hsep : IsSeparated (pullback.snd
      (𝔸(Idx f (Lc L (m + 1)) (Vc f L V (m + 1)); Spec (.of k)) ↘ Spec (.of k))
      (PS (k := k) m ↘ Spec (.of k))) := inferInstance
  have ha := eq_comp_section_of_reduced (pullback.snd _ _) (baseJ f L m V τ)
    (baseJ_snd f L m V τ) (g ≫ wP2 f L m V) (fun t => hg t)
  have hov : ((g ≫ wP2 f L m V) ≫ pullback.snd _ _) ≫ (PS (k := k) m ↘ Spec (.of k)) =
      g ≫ wP1 f L m V ≫ f := by
    calc _ = g ≫ (wP2 f L m V ≫ baseOver f L m V) := by simp [baseOver]
      _ = g ≫ wP1 f L m V ≫ f := by rw [← pullback.condition]
  calc g ≫ wP2 f L m V ≫ baseQ f L m V = (g ≫ wP2 f L m V) ≫ baseQ f L m V := by simp
    _ = (((g ≫ wP2 f L m V) ≫ pullback.snd _ _) ≫ baseJ f L m V τ) ≫ baseQ f L m V := by
      rw [← ha]
    _ = _ := by
      rw [Category.assoc, show baseJ f L m V τ ≫ baseQ f L m V = _ from baseJ_fst f L m V τ,
        ← Category.assoc, hov, Category.assoc]

/-- The universal section `wTau i`, pulled back along `g : T ⟶ W` lying over the `k`-point `τ`
of the tuple space, is the pullback of the section `sec (τ i)` of `L` along `g ≫ wP1`
(under the comparison isomorphism `g^* wP1^* L ≅ (g ≫ wP1)^* L`). -/
theorem pullbackComp_pullbackGlobalSections_wTau {T : Scheme.{u}} (g : T ⟶ WS f L m V)
    (hg : g ≫ wP2 f L m V ≫ baseQ f L m V =
      (g ≫ wP1 f L m V ≫ f) ≫ tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ)
    (i : Fin (m + 1)) :
    ((Scheme.Modules.pullbackComp g (wP1 f L m V)).hom.app L).app ⊤
      (pullbackGlobalSections g (wL f L m V) (wTau f L m V i)) =
      pullbackGlobalSections (g ≫ wP1 f L m V) L (sec (τ i)) := by
  have hsec : sec (τ i) = ∑ j : Fin (Module.finrank k V),
      (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f (coords (τ i) j)) •
        sec ((familyOf f V).basis j) := by
    have h2 : V.subtype (τ i) = ∑ j, coords (τ i) j • V.subtype (Module.finBasis k V j) := by
      have h3 := congrArg V.subtype ((Module.finBasis k V).sum_repr (τ i))
      rw [map_sum] at h3
      simp only [map_smul] at h3
      exact h3.symm
    exact h2
  have hsm : ∀ (N N' : T.Modules) (φ : N ⟶ N') (r : Γ(T, ⊤)) (x : Γ(N, ⊤)),
      φ.app ⊤ (r • x) = r • φ.app ⊤ x := fun N N' φ r x =>
    (φ.val.app (Opposite.op ⊤)).hom.map_smul r x
  rw [hsec]
  unfold wTau
  simp only [map_sum]
  refine (Fintype.sum_equiv Equiv.ulift _ _ fun j => ?_)
  rw [SectionsEqualizer.pullbackGlobalSections_smul, hsm,
    SectionsEqualizer.pullbackGlobalSections_comp]
  erw [SectionsEqualizer.pullbackGlobalSections_smul]
  congr 1
  have e : ∀ x, g.appTop ((wP2 f L m V ≫ baseQ f L m V).appTop x) =
      (g ≫ wP2 f L m V ≫ baseQ f L m V).appTop x := fun x => by
    rw [Scheme.Hom.comp_appTop]; rfl
  have hc : (tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ).appTop
      (AffineSpace.coord (Spec (.of k)) (⟨i, j⟩ : Idx f (Lc L (m + 1)) (Vc f L V (m + 1)))) =
      (Scheme.ΓSpecIso (.of k)).inv (coords (τ i) j.down) := by
    unfold tuplePoint; rw [AffineSpace.homOfVector_appTop_coord]
  rw [e, hg]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc]
  rfl

/-- Over `g : T ⟶ W` lying over the `k`-point `τ`, the pullback of the universal base locus
is the pullback of the base locus of `τ`. -/
theorem zeroScheme_comap_wTau {T : Scheme.{u}} (g : T ⟶ WS f L m V)
    (hg : g ≫ wP2 f L m V ≫ baseQ f L m V =
      (g ≫ wP1 f L m V ≫ f) ≫ tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ)
    (i : Fin (m + 1)) :
    (Stacks.Divisors.zeroScheme (WS f L m V) (wL f L m V) (wTau f L m V i)).comap g =
      (Stacks.Divisors.zeroScheme X L (sec (τ i))).comap (g ≫ wP1 f L m V) := by
  rw [← Stacks.Divisors.zeroScheme_pullback g, ← Stacks.Divisors.zeroScheme_pullback]
  exact zeroScheme_eq_of_iso ((Scheme.Modules.pullbackComp g (wP1 f L m V)).app L)
    (pullbackComp_pullbackGlobalSections_wTau f L m V τ g hg i)

/-- Over the section `baseJ τ`, the universal base locus is the base locus of `τ`. -/
theorem mem_baseLocus_wTau_iff (w : WS f L m V) (hw : wP2 f L m V w ∈ Set.range (baseJ f L m V τ)) :
    w ∈ baseLocus (fun i => wTau f L m V i) ↔ wP1 f L m V w ∈ baseLocus (fun i => sec (τ i)) := by
  set g := (WS f L m V).fromSpecResidueField w with hgdef
  have hgp : ∀ t, g t = w := fun t => Scheme.fromSpecResidueField_apply _ _
  have hg := comp_wP2_baseQ_of_reduced f L m V τ g (fun t => by rw [hgp]; exact hw)
  set t : Spec ((WS f L m V).residueField w) := IsLocalRing.closedPoint _
  have key : ∀ i, w ∈ (Stacks.Divisors.zeroScheme (WS f L m V) (wL f L m V) (wTau f L m V i)).support ↔
      wP1 f L m V w ∈ (Stacks.Divisors.zeroScheme X L (sec (τ i))).support := fun i => by
    have h1 := congrArg (fun I => t ∈ I.support) (zeroScheme_comap_wTau f L m V τ g hg i)
    simp only [Scheme.IdealSheafData.support_comap, eq_iff_iff] at h1
    have h2 : g t ∈ (Stacks.Divisors.zeroScheme (WS f L m V) (wL f L m V) (wTau f L m V i)).support ↔
        (g ≫ wP1 f L m V) t ∈ (Stacks.Divisors.zeroScheme X L (sec (τ i))).support := h1
    rw [Scheme.Hom.comp_apply, hgp] at h2
    exact h2
  exact forall_congr' key

/-- `graphΞ` lands in the universal base-point-free open. -/
theorem graphΞ_mem_wU (u : (baseFreeOpen (fun i => sec (τ i)) : Scheme.{u})) :
    graphΞ f L m V τ u ∈ wU f L m V := by
  intro h
  have hw : wP2 f L m V (graphΞ f L m V τ u) ∈ Set.range (baseJ f L m V τ) := by
    rw [← Scheme.Hom.comp_apply, graphΞ_snd]
    exact ⟨_, rfl⟩
  have h2 := (mem_baseLocus_wTau_iff f L m V τ _ hw).1 h
  rw [← Scheme.Hom.comp_apply, graphΞ_fst] at h2
  exact u.2 h2

/-- The structure map of `W` over `k` factors through `ℙᵐ` along `baseJ`. -/
theorem comp_wP1_f_of_hq {T : Scheme.{u}} (g' : T ⟶ WS f L m V) (q : T ⟶ PS (k := k) m)
    (hq : g' ≫ wP2 f L m V = q ≫ baseJ f L m V τ) :
    g' ≫ wP1 f L m V ≫ f = q ≫ (PS (k := k) m ↘ Spec (.of k)) := by
  have h : wP1 f L m V ≫ f = wP2 f L m V ≫ baseOver f L m V := pullback.condition
  rw [h, ← Category.assoc, hq]
  simp [baseOver]

/-- The pullback of the universal section `τᵢ` along a morphism over the section `baseJ τ` is the
pullback of the section `τᵢ` of `L`. -/
theorem pullbackGlobalSections_wTau {T : Scheme.{u}} (g' : T ⟶ WS f L m V)
    (q : T ⟶ PS (k := k) m) (hq : g' ≫ wP2 f L m V = q ≫ baseJ f L m V τ) (i : Fin (m + 1)) :
    (pullbackCompIsoOfEq g' (wP1 f L m V) rfl L).hom.app ⊤
        (pullbackGlobalSections g' (wL f L m V) (wTau f L m V i)) =
      pullbackGlobalSections (g' ≫ wP1 f L m V) L (sec (τ i)) := by
  have hsec : sec (τ i) = ∑ j : Fin (Module.finrank k (V : Type _)),
      (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f (coords (τ i) j)) •
      (familyOf f V).sectionOf ((familyOf f V).basis j) := by
    have h3 := congrArg V.subtype ((Module.finBasis k V).sum_repr (τ i))
    rw [map_sum] at h3
    simp only [map_smul] at h3
    exact h3.symm
  unfold wTau
  rw [map_sum, map_sum, hsec, map_sum]
  refine Fintype.sum_equiv Equiv.ulift _ _ (fun j => ?_)
  have hcoef : g'.appTop ((wP2 f L m V ≫ baseQ f L m V).appTop
        (AffineSpace.coord (Spec (.of k)) (⟨i, j⟩ : Idx f (Lc L (m + 1)) (Vc f L V (m + 1))))) =
      (g' ≫ wP1 f L m V).appTop (Stacks.Bertini.baseRingHom k f (coords (τ i) j.down)) := by
    have h1 : g'.appTop ((wP2 f L m V ≫ baseQ f L m V).appTop
        (AffineSpace.coord (Spec (.of k)) (⟨i, j⟩ : Idx f (Lc L (m + 1)) (Vc f L V (m + 1))))) =
        (g' ≫ wP2 f L m V ≫ baseQ f L m V).appTop
        (AffineSpace.coord (Spec (.of k)) (⟨i, j⟩ : Idx f (Lc L (m + 1)) (Vc f L V (m + 1)))) := by
      rw [Scheme.Hom.comp_appTop]; rfl
    have e : q ≫ baseJ f L m V τ ≫ baseQ f L m V =
        (q ≫ (PS (k := k) m ↘ Spec (.of k))) ≫
          tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ := by
      simp [baseQ]
    rw [h1, ← Category.assoc, hq, Category.assoc, e, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.comp_apply]
    have h2 : (tuplePoint f (Lc L (m + 1)) (Vc f L V (m + 1)) τ).appTop
        (AffineSpace.coord (Spec (.of k)) (⟨i, j⟩ : Idx f (Lc L (m + 1)) (Vc f L V (m + 1)))) =
        (Scheme.ΓSpecIso (.of k)).inv (coords (τ i) j.down) := by
      unfold tuplePoint
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    rw [h2]
    have h3 : (g' ≫ wP1 f L m V).appTop (Stacks.Bertini.baseRingHom k f (coords (τ i) j.down)) =
        (g' ≫ wP1 f L m V ≫ f).appTop ((Scheme.ΓSpecIso (.of k)).inv (coords (τ i) j.down)) := by
      rw [← Category.assoc g' (wP1 f L m V) f, Scheme.Hom.comp_appTop (g' ≫ wP1 f L m V) f]
      rfl
    rw [h3, comp_wP1_f_of_hq f L m V τ g' q hq, Scheme.Hom.comp_appTop]
  rw [SectionsEqualizer.pullbackGlobalSections_smul, Scheme.Modules.Hom.app_smul,
    SectionsEqualizer.pullbackGlobalSections_smul, hcoef]
  congr 1
  exact app_pullbackCompIsoOfEq g' (wP1 f L m V) rfl L _

/-- (Sorry, task) **Compatibility of the universal graph map with base change along `baseJ τ`.** -/
theorem wGraphMap_compat {T : Scheme.{u}} (g : T ⟶ (wU f L m V : Scheme.{u})) (q : T ⟶ PS (k := k) m)
    (hq : g ≫ (wU f L m V).ι ≫ wP2 f L m V = q ≫ baseJ f L m V τ) :
    ∃ h : T ⟶ (baseFreeOpen (fun i => sec (τ i)) : Scheme.{u}),
      h ≫ (baseFreeOpen (fun i => sec (τ i))).ι = g ≫ (wU f L m V).ι ≫ wP1 f L m V ∧
      g ≫ wGraphMap f L m V = h ≫ graphMap (fun i => sec (τ i)) f := by
  classical
  have hq' : (g ≫ (wU f L m V).ι) ≫ wP2 f L m V = q ≫ baseJ f L m V τ := by
    rw [Category.assoc]; exact hq
  have hrange : Set.range (g ≫ (wU f L m V).ι ≫ wP1 f L m V) ⊆
      Set.range (baseFreeOpen (fun i => sec (τ i))).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    intro hmem
    refine (g t).2 ((mem_baseLocus_wTau_iff f L m V τ ((wU f L m V).ι (g t)) ?_).mpr hmem)
    refine ⟨q t, ?_⟩
    exact (congrArg (fun φ : T ⟶ BaseS f L m V => φ t) hq).symm
  set h := IsOpenImmersion.lift (baseFreeOpen (fun i => sec (τ i))).ι
    (g ≫ (wU f L m V).ι ≫ wP1 f L m V) hrange with hh_def
  have hh : h ≫ (baseFreeOpen (fun i => sec (τ i))).ι = g ≫ (wU f L m V).ι ≫ wP1 f L m V :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨h, hh, ?_⟩
  have hh' : h ≫ (baseFreeOpen (fun i => sec (τ i))).ι = (g ≫ (wU f L m V).ι) ≫ wP1 f L m V := by
    rw [hh, Category.assoc]
  have hιU := generatesStalks_baseFreeOpen (L := wL f L m V) (fun i => wTau f L m V i)
  have hιτ := generatesStalks_baseFreeOpen (L := L) (fun i => sec (τ i))
  have hga := generatesStalks_pullbackGlobalSections_of_comp (wU f L m V).ι g rfl _ _ hιU
  have hga2 := generatesStalks_pullbackGlobalSections_of_comp
    (baseFreeOpen (fun i => sec (τ i))).ι h hh' L _ hιτ
  unfold wGraphMap graphMap
  rw [comp_toProjectiveSpaceOver_pgs (wU f L m V).ι g rfl (wL f L m V)
      (fun i => wTau f L m V i) hιU hga (wP1 f L m V ≫ f),
    comp_toProjectiveSpaceOver_pgs (baseFreeOpen (fun i => sec (τ i))).ι h hh' L
      (fun i => sec (τ i)) hιτ hga2 f,
    toProjectiveSpaceOver_pullback_congr (wP1 f L m V) (g ≫ (wU f L m V).ι) L
      (fun i => wTau f L m V i) (fun i => sec (τ i))
      (pullbackGlobalSections_wTau f L m V τ _ q hq') hga hga2]
  simp only [Category.assoc]

end Fibre

/-- **Fibre over the good open (inequality 1).**  Over `U = X ∖ B(τ)`, the fibre of `π` over
`baseJ τ b = (τ, b)` is homeomorphic to `gfib τ b`.
Math: over `U` the closed subscheme `Y` is the graph of the (universal) graph map, so the fibre of `π`
over `(τ, b)` is `U ×_{ℙᵐ} Spec κ(b)`, whose underlying space is `φ_τ⁻¹(b) = gfib τ b`
since `Spec κ(b) → ℙᵐ` is a monomorphism (Stacks 01KM / 01L7).  Needs: compatibility of the universal
graph map `wGraphMap` with the base change `X ×ₖ Spec κ(b) → W` along `baseJ τ` (`graphMap` is
compatible with pullback of sections, `Stacks.ProjectiveFromSections`).
Size estimate: ≈ 1 day. -/
theorem graphπ_fibre_open (τ : Fin (m + 1) → V) (b : PS (k := k) m) :
    Nonempty (gfib (f := f) (fun i => sec (τ i)) b ≃ₜ fibA f L m V τ (baseJ f L m V τ b)) := by
  classical
  -- the section `Ξ : U ⟶ W`, factored through `wU`
  have hrange : Set.range (graphΞ f L m V τ) ⊆ Set.range (wU f L m V).ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact graphΞ_mem_wU f L m V τ u
  let Ξ' := IsOpenImmersion.lift (wU f L m V).ι (graphΞ f L m V τ) hrange
  have hΞ' : Ξ' ≫ (wU f L m V).ι = graphΞ f L m V τ := IsOpenImmersion.lift_fac _ _ _
  -- `Ξ'` commutes with the graph maps
  have hC : Ξ' ≫ wGraphMap f L m V = graphMap (fun i => sec (τ i)) f := by
    obtain ⟨h, h1, h2⟩ := wGraphMap_compat f L m V τ Ξ' (graphMap (fun i => sec (τ i)) f)
      (by rw [reassoc_of% hΞ', graphΞ_snd])
    rw [reassoc_of% hΞ', graphΞ_fst] at h1
    have : h = 𝟙 _ := by
      rw [← cancel_mono (baseFreeOpen (fun i => sec (τ i))).ι, h1, Category.id_comp]
    rw [h2, this, Category.id_comp]
  -- `Ξ' u` lies in the graph `Z_U`
  have hΛ : Ξ' ≫ pullback.lift (wGraphMap f L m V) ((wU f L m V).ι ≫ wPS f L m V)
      (Subsingleton.elim _ _) = graphMap (fun i => sec (τ i)) f ≫
        pullback.diagonal (terminal.from (PS (k := k) m)) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
      exact hC
    · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
      rw [reassoc_of% hΞ']
      show graphΞ f L m V τ ≫ wP2 f L m V ≫ pullback.snd _ _ = _
      rw [← Category.assoc, graphΞ_snd, Category.assoc, baseJ_snd, Category.comp_id]
  have hZU : ∀ u, Ξ' u ∈ graphZU f L m V := by
    intro u
    refine ⟨(pullback.lift Ξ' (graphMap (fun i => sec (τ i)) f) hΛ) u, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  have hZ : ∀ u, graphΞ f L m V τ u ∈ graphZ f L m V := fun u =>
    Or.inr ⟨Ξ' u, hZU u, by rw [← Scheme.Hom.comp_apply, hΞ']⟩
  have hιrange : Set.range (graphι f L m V) = graphZ f L m V := by
    exact (Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have hιemb : Topology.IsClosedEmbedding (graphι f L m V) := (graphι f L m V).isClosedEmbedding
  -- the map `F : gfib ⟶ fibA`
  let j : gfib (f := f) (fun i => sec (τ i)) b →
      ((baseFreeOpen (fun i => sec (τ i)) : X.Opens) : Scheme.{u}) := fun x => ⟨x.1, x.2.1⟩
  have key : ∀ x : gfib (f := f) (fun i => sec (τ i)) b,
      ∃ y : fibA f L m V τ (baseJ f L m V τ b),
        graphι f L m V y.1 = graphΞ f L m V τ (j x) := by
    intro x
    obtain ⟨hx, hφ⟩ := x.2
    have hmem := hZ (j x)
    rw [← hιrange] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine ⟨⟨y, ?_, ?_⟩, hy⟩
    · show graphπ f L m V y = baseJ f L m V τ b
      have : graphπ f L m V y = wP2 f L m V (graphι f L m V y) := rfl
      rw [this, hy, ← Scheme.Hom.comp_apply, graphΞ_snd, Scheme.Hom.comp_apply]
      exact congrArg _ hφ
    · show ¬ (wP1 f L m V (graphι f L m V y) ∈ baseLocus (fun i => sec (τ i)))
      rw [hy, ← Scheme.Hom.comp_apply, graphΞ_fst]
      exact hx
  choose F hF using key
  have hj : Continuous j := Continuous.subtype_mk continuous_subtype_val _
  have hFc : Continuous F := by
    refine continuous_induced_rng.2 ?_
    refine (hιemb.isInducing.continuous_iff).2 ?_
    have : (graphι f L m V).base ∘ (Subtype.val ∘ F) = (graphΞ f L m V τ).base ∘ j :=
      funext fun x => hF x
    rw [this]
    exact (graphΞ f L m V τ).continuous.comp hj
  -- `wP1 ∘ ι ∘ F` is the inclusion `gfib ⊆ X`
  have hGF : ∀ x, (wP1 f L m V) (graphι f L m V (F x).1) = x.1 := by
    intro x
    rw [hF x, ← Scheme.Hom.comp_apply, graphΞ_fst]
    rfl
  have hG : Continuous fun y : fibA f L m V τ (baseJ f L m V τ b) =>
      (wP1 f L m V) (graphι f L m V y.1) :=
    (wP1 f L m V).continuous.comp ((graphι f L m V).continuous.comp continuous_subtype_val)
  have hemb : Topology.IsEmbedding F := by
    have hval : Topology.IsInducing (Subtype.val : gfib (f := f) (fun i => sec (τ i)) b → X) :=
      Topology.IsInducing.subtypeVal
    have hcomp : (fun y : fibA f L m V τ (baseJ f L m V τ b) =>
        (wP1 f L m V) (graphι f L m V y.1)) ∘ F = Subtype.val := funext hGF
    refine ⟨Topology.IsInducing.of_comp hFc hG (hcomp ▸ hval), ?_⟩
    intro x x' hxx
    apply Subtype.ext
    rw [← hGF x, ← hGF x', hxx]
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy1, hy2⟩
    have hw2 : wP2 f L m V (graphι f L m V y) = baseJ f L m V τ b := hy1
    have hwr : wP2 f L m V (graphι f L m V y) ∈ Set.range (baseJ f L m V τ) := ⟨b, hw2.symm⟩
    have hwZ : graphι f L m V y ∈ graphZ f L m V := hιrange ▸ ⟨y, rfl⟩
    have hnb : graphι f L m V y ∉ baseLocus (fun i => wTau f L m V i) := fun h =>
      hy2 ((mem_baseLocus_wTau_iff f L m V τ _ hwr).1 h)
    obtain ⟨w', hw'Z, hw'⟩ : ∃ w' ∈ graphZU f L m V, (wU f L m V).ι w' = graphι f L m V y := by
      rcases hwZ with h | ⟨w', hw'Z, hw'⟩
      · exact absurd h hnb
      · exact ⟨w', hw'Z, hw'⟩
    rw [graphZU_eq] at hw'Z
    obtain ⟨z, hz⟩ := hw'Z
    let P := pullback (graphΛ f L m V) (pullback.diagonal (terminal.from (PS (k := k) m)))
    let ξ : Spec (P.residueField z) ⟶ P := P.fromSpecResidueField z
    let g' : Spec (P.residueField z) ⟶ (wU f L m V : Scheme.{u}) := ξ ≫ pullback.fst _ _
    let g : Spec (P.residueField z) ⟶ WS f L m V := g' ≫ (wU f L m V).ι
    have hgpt : ∀ t, g t = graphι f L m V y := by
      intro t
      show (wU f L m V).ι (pullback.fst (graphΛ f L m V)
        (pullback.diagonal (terminal.from (PS (k := k) m))) (P.fromSpecResidueField z t)) = _
      rw [Scheme.fromSpecResidueField_apply, hz, hw']
    have hP := comp_wP2_baseQ_of_reduced f L m V τ g (fun t => by rw [hgpt]; exact hwr)
    let q : Spec (P.residueField z) ⟶ PS (k := k) m := g ≫ wP2 f L m V ≫ pullback.snd _ _
    have hov : q ≫ (PS (k := k) m ↘ Spec (.of k)) = g ≫ wP1 f L m V ≫ f := by
      calc q ≫ (PS (k := k) m ↘ Spec (.of k)) = g ≫ (wP2 f L m V ≫ baseOver f L m V) := by
            simp [q, baseOver]
        _ = g ≫ wP1 f L m V ≫ f := by rw [← pullback.condition]
    have hq : g' ≫ (wU f L m V).ι ≫ wP2 f L m V = q ≫ baseJ f L m V τ := by
      refine pullback.hom_ext ?_ ?_
      · show g ≫ wP2 f L m V ≫ baseQ f L m V = _
        rw [hP, Category.assoc q (baseJ f L m V τ), baseJ_fst, ← Category.assoc q, hov]
      · rw [Category.assoc q (baseJ f L m V τ), baseJ_snd, Category.comp_id]
        simp [q, g]
    obtain ⟨h, h1, h2⟩ := wGraphMap_compat f L m V τ g' q hq
    have hE : g' ≫ wGraphMap f L m V = q := by
      show ξ ≫ pullback.fst _ _ ≫ wGraphMap f L m V = _
      rw [graphΛ_equalizer]
      simp [q, g, g', wPS]
    have hqh : q = h ≫ graphMap (fun i => sec (τ i)) f := hE.symm.trans h2
    have hgh : g = h ≫ graphΞ f L m V τ := by
      refine pullback.hom_ext ?_ ?_
      · show g ≫ wP1 f L m V = (h ≫ graphΞ f L m V τ) ≫ wP1 f L m V
        simp only [Category.assoc, graphΞ_fst, h1, g]
      · show g ≫ wP2 f L m V = _
        have : g ≫ wP2 f L m V = q ≫ baseJ f L m V τ := by
          simpa [g] using hq
        rw [this, hqh, Category.assoc]
        exact congrArg (h ≫ ·) (graphΞ_snd f L m V τ).symm
    let pt : (Spec (P.residueField z) : Scheme.{u}) := IsLocalRing.closedPoint (P.residueField z)
    have hupt : graphΞ f L m V τ (h pt) = graphι f L m V y := by
      calc _ = (h ≫ graphΞ f L m V τ) pt := rfl
        _ = g pt := by rw [hgh]
        _ = _ := hgpt pt
    have hφ : graphMap (fun i => sec (τ i)) f (h pt) = b := by
      have e1 : q pt = graphMap (fun i => sec (τ i)) f (h pt) := by
        rw [hqh, Scheme.Hom.comp_apply]
      have e2 : q pt = b := by
        show (g ≫ wP2 f L m V ≫ pullback.snd _ _) pt = b
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hgpt, hw2, ← Scheme.Hom.comp_apply,
          baseJ_snd]
        rfl
      rw [← e1, e2]
    refine ⟨⟨(h pt).1, (h pt).2, hφ⟩, ?_⟩
    apply Subtype.ext
    apply hιemb.injective
    rw [hF]
    exact hupt
  exact ⟨(isHomeomorph_iff_isEmbedding_surjective.2 ⟨hemb, hsurj⟩).homeomorph F⟩

/-- **Fibre over the base locus.**  If `B(τ)` is finite then the part of the fibre of `π` over
`(τ, b)` lying over `B(τ)` is finite and of dimension `≤ 0`.
Math: it is contained in the fibre of `W → BaseS` over `(τ, b)` above the finitely many points `x ∈ B(τ)`,
which are closed points (finite closed subset of a finite type `k`-scheme), i.e. in
`⊔_{x ∈ B(τ)} Spec (κ(x) ⊗ₖ κ(b))`; `κ(x)/k` is finite so this is a finite discrete space.
Size estimate: ≈ 0.5–1 day. -/
theorem graphπ_fibre_base [IsProper f] (τ : Fin (m + 1) → V)
    (hB : (baseLocus (fun i => sec (τ i))).Finite) (b : PS (k := k) m) :
    (fibB f L m V τ (baseJ f L m V τ b)).Finite ∧
      topologicalKrullDim (fibB f L m V τ (baseJ f L m V τ b)) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  haveI : LocallyOfFiniteType f := inferInstance
  exact finite_dim_le_zero_of_fibre f (baseOver f L m V) (graphι f L m V)
    (graphι f L m V).isEmbedding.injective _ (isClosed_baseLocus _) hB
    (baseJ f L m V τ b) (fibB f L m V τ (baseJ f L m V τ b)) fun y hy => ⟨hy.2, hy.1⟩


end Graph

/-- In a scheme locally of finite type over a field, an irreducible closed subset `W` not contained
in the closed set `G` has dimension `≤ dim (Gᶜ)` (it meets `Gᶜ` in a dense open of the same
dimension, Stacks 0A21). -/
theorem topologicalKrullDim_le_compl_of_isIrreducible {K : Type u} [Field K] {T : Scheme.{u}}
    (g : T ⟶ Spec (.of K)) [LocallyOfFiniteType g] {W G : Set T} (hW : IsClosed W)
    (hWi : IsIrreducible W) (hG : IsClosed G) (hWG : ¬ W ⊆ G) :
    topologicalKrullDim ↥W ≤ topologicalKrullDim ↥Gᶜ := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨W, hW⟩ : TopologicalSpace.Closeds T)
  have hrange : Set.range I.subschemeι = W := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I]
  have hemb : Topology.IsClosedEmbedding I.subschemeι := I.subschemeι.isClosedEmbedding
  let e : ↥I.subscheme ≃ₜ ↥W :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  haveI : IrreducibleSpace ↥W := Subtype.irreducibleSpace hWi
  haveI : IrreducibleSpace ↥I.subscheme := e.irreducibleSpace_iff.mpr inferInstance
  have hU : IsOpen (I.subschemeι ⁻¹' Gᶜ) := hG.isOpen_compl.preimage I.subschemeι.continuous
  have hne : (I.subschemeι ⁻¹' Gᶜ).Nonempty := by
    obtain ⟨w, hwW, hwG⟩ := Set.not_subset.mp hWG
    rw [← hrange] at hwW
    obtain ⟨c, rfl⟩ := hwW
    exact ⟨c, hwG⟩
  have h1 := topologicalKrullDim_eq_of_isOpen K I.subscheme (I.subschemeι ≫ g) _ hU hne
  have h2 : topologicalKrullDim ↥I.subscheme = topologicalKrullDim ↥W :=
    e.isHomeomorph.topologicalKrullDim_eq
  have h3 : topologicalKrullDim ↥(I.subschemeι ⁻¹' Gᶜ) ≤ topologicalKrullDim ↥Gᶜ := by
    let f : ↥(I.subschemeι ⁻¹' Gᶜ) → ↥Gᶜ := fun x => ⟨I.subschemeι x.1, x.2⟩
    have hf : Continuous f := by fun_prop
    refine (Topology.IsInducing.of_comp hf continuous_subtype_val ?_).topologicalKrullDim_le
    exact hemb.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
  rw [← h2, h1]
  exact h3

/-- Dimension through irreducible components: if `dim F ≤ 0` and every irreducible component of `T`
not contained in `F` has dimension `≤ d`, then `dim T ≤ max d 0`. -/
theorem topologicalKrullDim_le_max_of_components {T : Type*} [TopologicalSpace T] (F : Set T)
    (d : WithBot ℕ∞) (h0 : topologicalKrullDim ↥F ≤ ((0 : ℕ) : WithBot ℕ∞))
    (hkey : ∀ W ∈ irreducibleComponents T, ¬ W ⊆ F → topologicalKrullDim ↥W ≤ d) :
    topologicalKrullDim T ≤ max d ((0 : ℕ) : WithBot ℕ∞) := by
  rw [Stacks.Chow.topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine iSup_le fun W => iSup_le fun hW => ?_
  by_cases hWF : W ⊆ F
  · exact (topologicalKrullDim_le_of_subset hWF).trans (h0.trans (le_max_right _ _))
  · exact (hkey W hW hWF).trans (le_max_left _ _)

/-- **Dimension of a fibre with a finite closed piece removed.**  Let `π : Y ⟶ S` be locally of finite
type, `s ∈ S` and `F ⊂ Y` closed with `π⁻¹(s) ∩ F` of dimension `≤ 0`.  Then
`dim π⁻¹(s) ≤ max (dim (π⁻¹(s) ∖ F), 0)`.
Math: the fibre `π⁻¹(s)` is a scheme locally of finite type over `κ(s)`, so it is a union of
irreducible components `C`, each either contained in `F` (then `dim C ≤ 0`) or meeting the open set
`π⁻¹(s) ∖ F` in a dense open subset, which has the same dimension as `C`
(dimension of an irreducible finite type scheme equals that of every nonempty open subset;
Stacks 0A21 / `Stacks.*Dimension*`).  (Not true for general topological spaces.)
Size estimate: ≈ 0.5–1 day. -/
theorem topologicalKrullDim_preimage_le_max {Y S : Scheme.{u}} (π : Y ⟶ S) [LocallyOfFiniteType π]
    (s : S) (F : Set Y) (hF : IsClosed F)
    (h0 : topologicalKrullDim ↥(π ⁻¹' {s} ∩ F) ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim ↥(π ⁻¹' {s}) ≤
      max (topologicalKrullDim ↥(π ⁻¹' {s} \ F)) ((0 : ℕ) : WithBot ℕ∞) := by
  have hfi : Topology.IsEmbedding (π.fiberι s) :=
    Topology.IsEmbedding.subtypeVal.comp (π.fiberHomeo s).isEmbedding
  let F0 : Set (π.fiber s) := π.fiberι s ⁻¹' F
  have hF0 : IsClosed F0 := hF.preimage (π.fiberι s).continuous
  have hA : topologicalKrullDim (π.fiber s) = topologicalKrullDim ↥(π ⁻¹' {s}) :=
    (π.fiberHomeo s).isHomeomorph.topologicalKrullDim_eq
  have hmem : ∀ x : π.fiber s, π.fiberι s x ∈ π ⁻¹' {s} := fun x => (π.fiberHomeo s x).2
  rw [← hA]
  refine (topologicalKrullDim_le_max_of_components F0 (topologicalKrullDim ↥(π ⁻¹' {s} \ F))
    ?_ ?_).trans ?_
  · refine le_trans ?_ h0
    let f : ↥F0 → ↥(π ⁻¹' {s} ∩ F) := fun x => ⟨π.fiberι s x.1, hmem x.1, x.2⟩
    have hf : Continuous f := by fun_prop
    refine (Topology.IsInducing.of_comp hf continuous_subtype_val ?_).topologicalKrullDim_le
    exact hfi.isInducing.comp Topology.IsInducing.subtypeVal
  · intro W hW hWF
    haveI : LocallyOfFiniteType (π.fiberToSpecResidueField s) := by
      dsimp only [Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber]
      infer_instance
    refine (topologicalKrullDim_le_compl_of_isIrreducible
      (K := S.residueField s) (π.fiberToSpecResidueField s)
      (isClosed_of_mem_irreducibleComponents W hW) hW.1 hF0 hWF).trans ?_
    let f : ↥F0ᶜ → ↥(π ⁻¹' {s} \ F) := fun x => ⟨π.fiberι s x.1, hmem x.1, x.2⟩
    have hf : Continuous f := by fun_prop
    refine (Topology.IsInducing.of_comp hf continuous_subtype_val ?_).topologicalKrullDim_le
    exact hfi.isInducing.comp Topology.IsInducing.subtypeVal
  · exact le_rfl

theorem fiberDimension_eq_preimage {Y S : Scheme.{u}} (π : Y ⟶ S) (s : S) :
    π.fiberDimension s = topologicalKrullDim ↥(π ⁻¹' {s}) :=
  (π.fiberHomeo s).isHomeomorph.topologicalKrullDim_eq

section Graph

variable (f L) (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (m)

/-- **Inequality 1.** -/
theorem gfib_dim_le_fiberDimension (τ : Fin (m + 1) → V) (b : PS (k := k) m) :
    topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b) ≤
      (graphπ f L m V).fiberDimension (baseJ f L m V τ b) := by
  obtain ⟨e⟩ := graphπ_fibre_open f L m V τ b
  rw [fiberDimension_eq_preimage]
  refine e.isHomeomorph.topologicalKrullDim_eq.le.trans ?_
  exact (Topology.IsEmbedding.inclusion (Set.diff_subset)).isInducing.topologicalKrullDim_le

/-- **Inequality 2.** -/
theorem fiberDimension_le_max [IsProper f] (τ : Fin (m + 1) → V)
    (hB : (baseLocus (fun i => sec (τ i))).Finite) (b : PS (k := k) m) :
    (graphπ f L m V).fiberDimension (baseJ f L m V τ b) ≤
      max (topologicalKrullDim (gfib (f := f) (fun i => sec (τ i)) b)) ((0 : ℕ) : WithBot ℕ∞) := by
  haveI := locallyOfFiniteType_graphπ f L m V
  obtain ⟨e⟩ := graphπ_fibre_open f L m V τ b
  rw [fiberDimension_eq_preimage]
  refine (topologicalKrullDim_preimage_le_max (graphπ f L m V) _ (graphB f L m V τ)
    (isClosed_graphB f L m V τ) (graphπ_fibre_base f L m V τ hB b).2).trans ?_
  exact max_le_max (e.isHomeomorph.topologicalKrullDim_eq.ge) le_rfl

end Graph

end KLOS.Ji.GFD3

end
