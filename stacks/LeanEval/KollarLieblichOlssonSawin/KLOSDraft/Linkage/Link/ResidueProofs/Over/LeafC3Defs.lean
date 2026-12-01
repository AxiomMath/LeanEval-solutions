module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafCGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3Charts

set_option maxSynthPendingDepth 3

/-!
# Leaf C3: definitions and easy topological facts (book 10.2.7 + 10.2.8)

Notation: `T = X_K`, `π = resPr : T → X`, `Y = T ×_X T` (`C3.Y`), `P = {p̃, q̃}` (`C3.PP`), and
`Y₀ = {y ∈ Y | y ∉ δ(T), fst y ∉ P, snd y ∉ P}` (`C3.Y0`), an open subset of `Y`.
Proved here: `dim_Y_le` (`dim Y ≤ n`), `isCompact_Y0`, `isOpen_Y0`, `mem_range_diagonal_of_eq`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme
open scoped CategoryTheory.Limits
open CategoryTheory.Limits (pullback)
open TopologicalSpace

universe u

namespace KLOS.Link.Res.C3

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- `Y = X_K ×_X X_K`. -/
abbrev Y (p : X) : Scheme.{u} := Limits.pullback (resPr f p) (resPr f p)

/-- `P = {p̃, q̃} ⊂ X_K`. -/
abbrev PP (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : Set (Xres f p) :=
  Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)

/-- The locus `Y₀`: off the diagonal, and both projections outside `P`. -/
def Y0 (p q : X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : Set (Y f p) :=
  {y | y ∉ Set.range (pullback.diagonal (resPr f p)) ∧
    pullback.fst (resPr f p) (resPr f p) y ∉ PP f p q φ hφ ∧
    pullback.snd (resPr f p) (resPr f p) y ∉ PP f p q φ hφ}

/-- Closed maps whose fibres are `T₁` (no specialization inside a fibre) do not raise the
topological Krull dimension. -/
theorem topologicalKrullDim_le_of_closedMap {Y T : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    [QuasiSober Y] (g : Y → T) (hc : Continuous g) (hcl : IsClosedMap g)
    (hfib : ∀ y y' : Y, y ⤳ y' → g y = g y' → y = y') :
    topologicalKrullDim Y ≤ topologicalKrullDim T := by
  let F : IrreducibleCloseds Y → IrreducibleCloseds T := fun Z =>
    ⟨g '' Z, Z.isIrreducible.image g hc.continuousOn, hcl _ Z.isClosed⟩
  refine Order.krullDim_le_of_strictMono F (fun Z₀ Z₁ h => ?_)
  have hle : g '' (Z₀ : Set Y) ⊆ g '' (Z₁ : Set Y) := Set.image_mono (le_of_lt h)
  refine lt_of_le_not_ge hle fun hge => ?_
  have hge' : g '' (Z₁ : Set Y) ⊆ g '' (Z₀ : Set Y) := hge
  obtain ⟨z₁, hz₁⟩ := QuasiSober.sober Z₁.isIrreducible Z₁.isClosed
  have hz₁mem : z₁ ∈ (Z₁ : Set Y) := hz₁.mem
  obtain ⟨z₀, hz₀, hgz⟩ := hge' ⟨z₁, hz₁mem, rfl⟩
  have hz₀₁ : z₀ ∈ (Z₁ : Set Y) := le_of_lt h hz₀
  have hspec : z₁ ⤳ z₀ := by
    rw [specializes_iff_mem_closure, hz₁.def]
    exact hz₀₁
  have := hfib z₁ z₀ hspec hgz.symm
  subst this
  have : (Z₁ : Set Y) ⊆ Z₀ := by
    rw [← hz₁.def]
    exact closure_minimal (Set.singleton_subset_iff.2 hz₀) Z₀.isClosed
  exact absurd h (not_lt_of_ge this)


theorem eq_of_specializes_of_finite {Y T : Scheme.{u}} (g : Y ⟶ T) [IsFinite g] {y y' : Y}
    (h : y ⤳ y') (hg : g y = g y') : y = y' := by
  have hqf : g.QuasiFiniteAt y := Scheme.Hom.quasiFiniteAt _ y
  have h1 := hqf.isClopen_singleton_asFiber.isClosed
  have h2 := (g.fiberHomeo (g y)).isClosed_image.2 h1
  simp only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply] at h2
  have hy' : g y' ∈ ({g y} : Set T) := by simp [hg]
  have hmem : (⟨y', hg.symm⟩ : g ⁻¹' {g y}) ∈ closure {(⟨y, rfl⟩ : g ⁻¹' {g y})} := by
    rw [← specializes_iff_mem_closure]
    exact (Topology.IsInducing.subtypeVal.specializes_iff).1 h
  rw [h2.closure_eq] at hmem
  simpa using (congrArg Subtype.val hmem).symm

/-- Two morphisms into `Y` whose composites with `fst`, `snd`, `resG'` agree lie over the
diagonal. -/
theorem mem_range_diagonal_of_eq {p : X} {T' : Scheme.{u}} (ψ : T' ⟶ Y f p)
    (h : ψ ≫ pullback.fst (resPr f p) (resPr f p) ≫ resG' f p =
      ψ ≫ pullback.snd (resPr f p) (resPr f p) ≫ resG' f p) (t : T') :
    ψ t ∈ Set.range (pullback.diagonal (resPr f p)) := by
  have h1 : ψ ≫ pullback.fst (resPr f p) (resPr f p) = ψ ≫ pullback.snd (resPr f p) (resPr f p) := by
    refine Limits.pullback.hom_ext ?_ ?_
    · have := pullback.condition (f := resPr f p) (g := resPr f p)
      show (ψ ≫ pullback.fst (resPr f p) (resPr f p)) ≫ resPr f p =
        (ψ ≫ pullback.snd (resPr f p) (resPr f p)) ≫ resPr f p
      rw [Category.assoc, Category.assoc, this]
    · show (ψ ≫ pullback.fst (resPr f p) (resPr f p)) ≫ resG f p =
        (ψ ≫ pullback.snd (resPr f p) (resPr f p)) ≫ resG f p
      rw [Category.assoc, Category.assoc]
      exact h
  have h2 : ψ = (ψ ≫ pullback.fst (resPr f p) (resPr f p)) ≫ pullback.diagonal (resPr f p) := by
    refine Limits.pullback.hom_ext ?_ ?_
    · simp
    · simp [h1]
  exact ⟨(ψ ≫ pullback.fst (resPr f p) (resPr f p)) t, by
    rw [← Scheme.Hom.comp_apply, ← h2]⟩

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- `π : X_K → X` is finite, unramified etc. (characteristic `0`, `p` closed). -/
theorem isFinite_resPr' (hX : NPVar X k f) (p : X) (hp : IsClosed {p}) : IsFinite (resPr f p) := by
  haveI := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨hfin, hunr⟩ := specMap_resHom_props f p hp
  exact isFinite_resPr f p

/-- The diagonal of `X_K ×_X X_K` is a closed subset. -/
theorem isClosed_range_diagonal (hX : NPVar X k f) (p : X) (hp : IsClosed {p}) :
    IsClosed (Set.range (pullback.diagonal (resPr f p))) := by
  haveI := isFinite_resPr' f hX p hp
  haveI : IsSeparated (resPr f p) := inferInstance
  exact (inferInstance : IsClosedImmersion
    (pullback.diagonal (resPr f p))).isClosedEmbedding.isClosed_range

/-- `Y = X_K ×_X X_K` is a noetherian topological space. -/
theorem noetherianSpace_Y (hX : NPVar X k f) (p : X) (hp : IsClosed {p}) :
    TopologicalSpace.NoetherianSpace (Y f p) := by
  haveI := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := isFinite_resPr' f hX p hp
  haveI : IsProper f := hX.isProper
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : CompactSpace (Xres f p) := QuasiCompact.compactSpace_of_compactSpace (resPr f p)
  haveI : CompactSpace (Y f p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (resPr f p) (resPr f p))
  haveI : IsLocallyNoetherian (Xres f p) := LocallyOfFiniteType.isLocallyNoetherian (resPr f p ≫ f)
  haveI : IsLocallyNoetherian (Y f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (resPr f p) (resPr f p))
  haveI : IsNoetherian (Y f p) := { }
  infer_instance

/-- `Y₀` is open. -/
theorem isOpen_Y0 (hX : NPVar X k f) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : IsOpen (Y0 f p q φ hφ) := by
  obtain ⟨hPc, hPf, -⟩ := Xres_points f hX p q hp hq hpns φ hφ
  have hPcl : IsClosed (PP f p q φ hφ) := by
    rw [← Set.biUnion_of_singleton (PP f p q φ hφ)]
    exact hPf.isClosed_biUnion (fun x hx => hPc x hx)
  have h1 : IsOpen (Set.range (pullback.diagonal (resPr f p)))ᶜ :=
    (isClosed_range_diagonal f hX p hp).isOpen_compl
  have h2 : IsOpen ((pullback.fst (resPr f p) (resPr f p)) ⁻¹' (PP f p q φ hφ)ᶜ) :=
    hPcl.isOpen_compl.preimage (pullback.fst (resPr f p) (resPr f p)).continuous
  have h3 : IsOpen ((pullback.snd (resPr f p) (resPr f p)) ⁻¹' (PP f p q φ hφ)ᶜ) :=
    hPcl.isOpen_compl.preimage (pullback.snd (resPr f p) (resPr f p)).continuous
  exact h1.inter (h2.inter h3)

/-- **C3a.**  `dim Y ≤ n`: `Y → X_K` is finite (base change of the finite `π`), so `dim Y ≤ dim X_K`,
and `dim X_K = dim X = n` (`dim_Xres`).  (Only `dim ≤` is needed; finite morphisms do not raise
the dimension: going-up/incomparability.) -/
theorem dim_Y_le {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n) (p : X)
    (hp : IsClosed {p}) : topologicalKrullDim (Y f p) ≤ n := by
  haveI := isFinite_resPr' f hX p hp
  have h1 : topologicalKrullDim (Y f p) ≤ topologicalKrullDim (Xres f p) :=
    topologicalKrullDim_le_of_closedMap (pullback.fst (resPr f p) (resPr f p))
      (pullback.fst (resPr f p) (resPr f p)).continuous
      (pullback.fst (resPr f p) (resPr f p)).isClosedMap
      (fun y y' h hg => eq_of_specializes_of_finite _ h hg)
  rw [dim_Xres f hX p hp, hdim] at h1
  exact h1

/-- **C3b.**  `Y₀` is compact: `Y` is a noetherian space (finite over the proper `K`-scheme `X_K`). -/
theorem isCompact_Y0 (hX : NPVar X k f) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : IsCompact (Y0 f p q φ hφ) :=
  by
  haveI := noetherianSpace_Y f hX p hp
  exact TopologicalSpace.NoetherianSpace.isCompact _

end KLOS.Link.Res.C3

end
