module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Facts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.Dim

set_option maxSynthPendingDepth 3

/-!
# The exceptional part of a fibre of a graph closure (helpers for `BertiniDecomp`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Topology Limits

universe u

namespace KLOS.Ji.BDa

/-- **Fibres without strict specializations are 0-dimensional.**  Let `h : S ⟶ R` be a map of
schemes, `T ⊆ S` irreducible closed with `closure (h '' T) = closure {ζ}`.  If no point of
`T ∩ h⁻¹ ζ` is a strict specialization of another, then `dim (T ∩ h⁻¹ ζ) ≤ 0`. -/
theorem dim_fibre_le_zero {S R : Scheme.{u}} (h : S ⟶ R) {T : Set S} (hT : IsIrreducible T)
    (hTc : IsClosed T) {ζ : R} (hζ : closure (h '' T) = closure {ζ})
    (hinc : ∀ z₁ ∈ T ∩ h ⁻¹' {ζ}, ∀ z₂ ∈ T ∩ h ⁻¹' {ζ}, z₁ ⤳ z₂ → z₁ = z₂) :
    topologicalKrullDim (T ∩ h ⁻¹' {ζ} : Set S) ≤ 0 := by
  set Y : Set S := T ∩ h ⁻¹' {ζ} with hY
  -- generic points of irreducible closed subsets of `Y` lie in `Y`
  have hgen : ∀ W : IrreducibleCloseds Y, ∃ ξ : S, ξ ∈ Y ∧
      closure (Subtype.val '' (W : Set Y)) = closure {ξ} := by
    intro W
    have hirr : IsIrreducible (closure (Subtype.val '' (W : Set Y))) :=
      (W.isIrreducible.image _ continuous_subtype_val.continuousOn).closure
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hirr isClosed_closure
    have hcl : closure (Subtype.val '' (W : Set Y)) = closure {ξ} := hξ.def.symm
    have hsub : closure (Subtype.val '' (W : Set Y)) ⊆ T :=
      closure_minimal (by rintro _ ⟨v, -, rfl⟩; exact v.2.1) hTc
    have hξT : ξ ∈ T := hsub (hξ.mem)
    obtain ⟨w, hw⟩ := W.isIrreducible.nonempty
    have hcont : Continuous h := h.continuous
    have h1 : h ξ ∈ closure {ζ} := by
      rw [← hζ]; exact subset_closure ⟨ξ, hξT, rfl⟩
    have h2 : ζ ∈ closure {h ξ} := by
      have : h '' closure {ξ} ⊆ closure {h ξ} := by
        refine (image_closure_subset_closure_image hcont).trans ?_
        rw [Set.image_singleton]
      have hwmem : (w : S) ∈ closure {ξ} := by
        rw [← hcl]; exact subset_closure ⟨w, hw, rfl⟩
      have := this ⟨w, hwmem, rfl⟩
      have hhw : h w = ζ := w.2.2
      rwa [hhw] at this
    have : h ξ = ζ := by
      have e : closure ({h ξ} : Set R) = closure {ζ} :=
        le_antisymm (closure_minimal (Set.singleton_subset_iff.2 h1) isClosed_closure)
          (closure_minimal (Set.singleton_subset_iff.2 h2) isClosed_closure)
      exact (inseparable_iff_closure_eq.2 e).eq
    exact ⟨ξ, ⟨hξT, this⟩, hcl⟩
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  by_contra hlen
  have hlen' : 0 < l.length := by
    by_contra hz
    apply hlen
    have : l.length = 0 := by omega
    rw [this]; rfl
  have hlt : l 0 < l ⟨1, by omega⟩ := by
    have := l.step ⟨0, hlen'⟩
    simpa using this
  set a := l 0 with ha
  set b := l ⟨1, by omega⟩ with hb
  obtain ⟨ξa, hξa, hca⟩ := hgen a
  obtain ⟨ξb, hξb, hcb⟩ := hgen b
  have hab : (a : Set Y) ⊆ b := hlt.le
  have hcl : closure (Subtype.val '' (a : Set Y)) ⊆ closure (Subtype.val '' (b : Set Y)) :=
    closure_mono (Set.image_mono hab)
  rw [hca, hcb] at hcl
  have hspec : ξb ⤳ ξa := specializes_iff_mem_closure.2 (hcl (subset_closure rfl))
  have heq : ξb = ξa := hinc ξb hξb ξa hξa hspec
  have hba : (b : Set Y) ⊆ a := by
    intro v hv
    have h1 : (v : S) ∈ closure (Subtype.val '' (a : Set Y)) := by
      rw [hca, ← heq, ← hcb]; exact subset_closure ⟨v, hv, rfl⟩
    have h2 : v ∈ closure (a : Set Y) := by
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]; exact h1
    rwa [a.isClosed.closure_eq] at h2
  exact hlt.ne (IrreducibleCloseds.ext (le_antisymm hab hba))

/-- In a Jacobson space the points of a finite closed set are closed. -/
theorem isClosed_singleton_of_mem_finite {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    [T0Space X] {B : Set X} (hB : B.Finite) (hBc : IsClosed B) {x : X} (hx : x ∈ B) :
    IsClosed ({x} : Set X) := by
  by_contra hxn
  have hcl : closure ({x} : Set X) ⊆ B := closure_minimal (Set.singleton_subset_iff.2 hx) hBc
  set Fc : Set X := {y | IsClosed ({y} : Set X)} ∩ closure {x} with hFc
  have hFfin : Fc.Finite := hB.subset (fun y hy => hcl hy.2)
  have hFclosed : IsClosed Fc := by
    have : Fc = ⋃ y ∈ Fc, ({y} : Set X) := by simp
    rw [this]
    exact hFfin.isClosed_biUnion fun y hy => hy.1
  have hZlc : IsLocallyClosed (closure ({x} : Set X) \ Fc) :=
    isClosed_closure.isLocallyClosed.inter hFclosed.isOpen_compl.isLocallyClosed
  have hxZ : x ∈ closure ({x} : Set X) \ Fc := ⟨subset_closure rfl, fun h => hxn h.1⟩
  obtain ⟨y, hyZ, hyc⟩ := (jacobsonSpace_iff_locallyClosed.1 ‹_›) _ ⟨x, hxZ⟩ hZlc
  exact hyZ.2 ⟨hyc, hyZ.1⟩

/-- **Points of `X ×_k R` over a closed point of `X` and a point of `R` form a set without strict
specializations.**  (The fibre of `X ×_k R → R` over such points is `Spec (κ(x) ⊗_k κ(r))`, finite
over `κ(r)` since `κ(x) / k` is finite.) -/
theorem eq_of_specializes_over_closed_point {X R : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (gR : R ⟶ Spec (.of k)) {x : X}
    (hx : IsClosed ({x} : Set X)) {w₁ w₂ : ↥(pullback f gR)}
    (h1 : pullback.fst f gR w₁ = x) (h2 : pullback.fst f gR w₂ = x)
    (hb : pullback.snd f gR w₁ = pullback.snd f gR w₂) (hs : w₁ ⤳ w₂) : w₁ = w₂ := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  set j := X.fromSpecResidueField x with hj
  haveI : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.1 hx
  haveI : LocallyOfFiniteType (j ≫ f) := inferInstance
  haveI : IsFinite (j ≫ f) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  have hpb₁ : IsPullback (pullback.fst (pullback.fst f gR) j) (pullback.snd (pullback.fst f gR) j)
      (pullback.fst f gR) j := IsPullback.of_hasPullback _ _
  have hpb₂ : IsPullback (pullback.fst f gR) (pullback.snd f gR) f gR := IsPullback.of_hasPullback _ _
  have hpb := hpb₁.flip.paste_vert hpb₂
  haveI : IsFinite (pullback.fst (pullback.fst f gR) j ≫ pullback.snd f gR) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hpb inferInstance
  haveI : IsClosedImmersion (pullback.fst (pullback.fst f gR) j) := inferInstance
  obtain ⟨y₀, hy₀⟩ : x ∈ Set.range j := by rw [hj, Scheme.range_fromSpecResidueField]; rfl
  obtain ⟨s₁, hs₁, -⟩ := Scheme.Pullback.exists_preimage_pullback w₁ y₀ (by rw [h1, hy₀])
  obtain ⟨s₂, hs₂, -⟩ := Scheme.Pullback.exists_preimage_pullback w₂ y₀ (by rw [h2, hy₀])
  have hspec : s₁ ⤳ s₂ := by
    rw [← (pullback.fst (pullback.fst f gR) j).isClosedEmbedding.isInducing.specializes_iff, hs₁, hs₂]
    exact hs
  have := eq_of_specializes_of_base_eq_of_isIntegralHom
    (pullback.fst (pullback.fst f gR) j ≫ pullback.snd f gR) hspec (by
      show pullback.snd f gR (pullback.fst (pullback.fst f gR) j s₁) =
        pullback.snd f gR (pullback.fst (pullback.fst f gR) j s₂)
      rw [hs₁, hs₂]; exact hb)
  rw [← hs₁, ← hs₂, this]

theorem closure_image_closure_singleton {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {h : α → β} (hc : Continuous h) (g : α) : closure (h '' closure {g}) = closure {h g} := by
  apply le_antisymm
  · refine closure_minimal ?_ isClosed_closure
    refine (image_closure_subset_closure_image hc).trans ?_
    rw [Set.image_singleton]
  · exact closure_mono (Set.singleton_subset_iff.2 ⟨g, subset_closure rfl, rfl⟩)

section Graph

open KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

/-- **The exceptional part of a fibre is 0-dimensional.**  Let `(X', p, q)` be a graph closure with
*finite* base locus `B`.  If `p g ∈ B`, then `dim closure {g} ≤ dim closure {q g}`.
Proof: `B` consists of closed points (Jacobson); `ψ = (p, q) : X' → X ×_k ℙᵐ` is finite, so it
preserves dimension (`dim_fibre_le_zero` + incomparability); and the points of `X ×_k ℙᵐ` over a
closed point of `X` and a point of `ℙᵐ` form a set without strict specializations
(`eq_of_specializes_over_closed_point`), so the projection to `ℙᵐ` does not raise dimension. -/
theorem dim_closure_exceptional_le [IsProper f]
    (hfin : (baseLocus σ).Finite)
    {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}
    (hG : IsGraphClosure σ f X' p q) (g : X') (hp : p g ∈ baseLocus σ) :
    topologicalKrullDim (closure {g} : Set X') ≤
      topologicalKrullDim (closure {q g} : Set (projectiveSpaceOver m (Spec (.of k)))) := by
  haveI := hG.isIntegral
  haveI := hG.isProper_p
  haveI := hG.isProper_q
  set gR := projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) with hgR
  haveI : LocallyOfFiniteType gR := inferInstance
  haveI : QuasiCompact gR := inferInstance
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hxc : IsClosed ({p g} : Set X) :=
    isClosed_singleton_of_mem_finite hfin (isClosed_baseLocus σ) hp
  set M := pullback f gR with hM
  set ψ : X' ⟶ M := pullback.lift p q hG.over_k.symm with hψ
  haveI : IsFinite ψ := hG.finite_pq
  haveI : IsIntegralHom ψ := inferInstance
  have hψ1 : ψ ≫ pullback.fst f gR = p := pullback.lift_fst _ _ _
  have hψ2 : ψ ≫ pullback.snd f gR = q := pullback.lift_snd _ _ _
  set gM : M ⟶ Spec (.of k) := pullback.fst f gR ≫ f with hgM
  haveI : LocallyOfFiniteType (pullback.fst f gR) := inferInstance
  haveI : LocallyOfFiniteType gM := inferInstance
  haveI : QuasiCompact gM := inferInstance
  haveI : LocallyOfFiniteType (p ≫ f) := inferInstance
  haveI : QuasiCompact (p ≫ f) := inferInstance
  have hψM : ψ ≫ gM = p ≫ f := by rw [hgM, ← Category.assoc, hψ1]
  have hMR : pullback.snd f gR ≫ gR = gM := by rw [hgM, pullback.condition]
  set w : M := ψ g with hw
  have hT : IsIrreducible (closure {g} : Set X') := isIrreducible_singleton.closure
  -- Step A: `ψ` is integral, so it preserves dimension
  have himgA : closure (ψ '' (closure {g} : Set X')) = closure {w} :=
    closure_image_closure_singleton ψ.continuous g
  have hformA := KLOS.Chow.N2.dim_formula (p ≫ f) gM ψ hψM hT isClosed_closure w himgA
  have hincA : ∀ z₁ ∈ (closure {g} : Set X') ∩ ψ ⁻¹' {w}, ∀ z₂ ∈ (closure {g} : Set X') ∩ ψ ⁻¹' {w},
      z₁ ⤳ z₂ → z₁ = z₂ := fun z₁ h₁ z₂ h₂ hs =>
    eq_of_specializes_of_base_eq_of_isIntegralHom ψ hs (h₁.2.trans h₂.2.symm)
  have hA := dim_fibre_le_zero ψ hT isClosed_closure himgA hincA
  -- Step B: the projection to `ℙᵐ` has 0-dimensional fibres over closed points of `X`
  have hTw : IsIrreducible (closure {w} : Set M) := isIrreducible_singleton.closure
  have himgB : closure (pullback.snd f gR '' (closure {w} : Set M)) = closure {pullback.snd f gR w} :=
    closure_image_closure_singleton (pullback.snd f gR).continuous w
  have hformB := KLOS.Chow.N2.dim_formula gM gR (pullback.snd f gR) hMR hTw isClosed_closure
    (pullback.snd f gR w) himgB
  have hfstw : ∀ z ∈ (closure {w} : Set M), pullback.fst f gR z = p g := by
    intro z hz
    have h1 : pullback.fst f gR z ∈ closure ({pullback.fst f gR w} : Set X) :=
      (closure_image_closure_singleton (pullback.fst f gR).continuous w) ▸
        subset_closure (Set.mem_image_of_mem _ hz)
    have : pullback.fst f gR w = p g := by rw [hw, ← hψ1]; rfl
    rw [this, hxc.closure_eq] at h1
    exact h1
  have hincB : ∀ z₁ ∈ (closure {w} : Set M) ∩ pullback.snd f gR ⁻¹' {pullback.snd f gR w},
      ∀ z₂ ∈ (closure {w} : Set M) ∩ pullback.snd f gR ⁻¹' {pullback.snd f gR w},
      z₁ ⤳ z₂ → z₁ = z₂ := fun z₁ h₁ z₂ h₂ hs =>
    eq_of_specializes_over_closed_point f gR hxc (hfstw z₁ h₁.1) (hfstw z₂ h₂.1)
      (h₁.2.trans h₂.2.symm) hs
  have hB := dim_fibre_le_zero (pullback.snd f gR) hTw isClosed_closure himgB hincB
  have hqg : pullback.snd f gR w = q g := by rw [hw, ← hψ2]; rfl
  rw [hqg] at hformB hB
  rw [hformA]
  calc topologicalKrullDim (closure {w} : Set M) + topologicalKrullDim (closure {g} ∩ ψ ⁻¹' {w} : Set X')
      ≤ topologicalKrullDim (closure {w} : Set M) + 0 := by gcongr
    _ = topologicalKrullDim (closure {w} : Set M) := add_zero _
    _ = topologicalKrullDim (closure {q g} : Set (projectiveSpaceOver m (Spec (.of k)))) +
        topologicalKrullDim (closure {w} ∩ pullback.snd f gR ⁻¹' {q g} : Set M) := hformB
    _ ≤ topologicalKrullDim (closure {q g} : Set (projectiveSpaceOver m (Spec (.of k)))) + 0 := by gcongr
    _ = _ := add_zero _

end Graph

end KLOS.Ji.BDa

end
