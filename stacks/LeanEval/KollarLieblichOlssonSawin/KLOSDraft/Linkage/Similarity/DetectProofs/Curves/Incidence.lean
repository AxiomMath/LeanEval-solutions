module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.FibreLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.ParamDict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.SpreadOut
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

set_option maxSynthPendingDepth 3

/-!
# The incidence set of a tuple of linear systems (rational points)

For finite-dimensional linear systems `V i ⊆ Γ(X, L i)` (`i : Fin r`) on a `k`-scheme `X` proper over
`k`, the universal tuple of sections lives on `W = 𝔸(ι; X)` (`ι = Σ i, Fin (dim V i)`), and the
incidence `I ⊆ W` is the common zero set of the universal sections, intersected with `Z`. Its image
`B ⊆ 𝔸(ι; Spec k)` under the proper projection is closed, and the `k`-rational points of `B` are
the tuples `s` with `Z ∩ ⋂ Z(sᵢ) ≠ ∅`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Lsim.Avoid

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules) [∀ i, IsInvertibleModule X (L i)]
  (V : ∀ i, LinSys f (L i)) [∀ i, FiniteDimensional k (V i)]

/-- Index set of the coordinates of the tuple space `∏ V i`. -/
abbrev Idx : Type u := Σ i : Fin r, (familyOf f (V i)).basisIndex

/-- The universal total space `𝔸(ι; X)`. -/
abbrev TotalSpace : Scheme.{u} := 𝔸(Idx f L V; X)

/-- The parameter space `𝔸(ι; Spec k)`. -/
abbrev ParamSpace : Scheme.{u} := 𝔸(Idx f L V; Spec (.of k))

/-- The projection to the parameter space. -/
def totalToParam : TotalSpace f L V ⟶ ParamSpace f L V := AffineSpace.map _ f

instance [IsProper f] : IsProper (totalToParam f L V) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
    (AffineSpace.isPullback_map (n := Idx f L V) f).flip inferInstance

/-- The projection from the total space to the parameter space of the `i`-th family. -/
def rho (i : Fin r) : TotalSpace f L V ⟶ (familyOf f (V i)).parameterSpace :=
  AffineSpace.reindex (fun j => (⟨i, j⟩ : Idx f L V)) X

/-- The incidence set: pairs (tuple of sections, point of `Z`) where all the sections vanish. -/
def incidence (Z : Set X) : Set (TotalSpace f L V) :=
  (𝔸(Idx f L V; X) ↘ X) ⁻¹' Z ∩ ⋂ i, rho f L V i ⁻¹' ((familyOf f (V i)).universalDivisor.support : Set _)

theorem isClosed_incidence (Z : Set X) (hZ : IsClosed Z) : IsClosed (incidence f L V Z) := by
  refine (hZ.preimage (𝔸(Idx f L V; X) ↘ X).continuous).inter (isClosed_iInter fun i => ?_)
  exact ((familyOf f (V i)).universalDivisor.support.isClosed).preimage (rho f L V i).continuous

/-- The `k`-rational point of the parameter space attached to a tuple `s`. -/
def tuplePoint (s : ∀ i, V i) : Spec (.of k) ⟶ ParamSpace f L V :=
  AffineSpace.homOfVector (𝟙 (Spec (.of k)))
    (fun j => (Scheme.ΓSpecIso (.of k)).inv (coords (s j.1) j.2.down))

/-- The coordinates of a tuple. -/
def tupleCoords (s : ∀ i, V i) (j : Idx f L V) : k := coords (s j.1) j.2.down

/-- The section `X → 𝔸(ι; X)` classifying the rational tuple `s`. -/
def tupleSection (s : ∀ i, V i) : X ⟶ TotalSpace f L V :=
  AffineSpace.homOfVector (𝟙 X)
    (fun j => f.appTop ((Scheme.ΓSpecIso (.of k)).inv (tupleCoords f L V s j)))

theorem tupleSection_over (s : ∀ i, V i) :
    tupleSection f L V s ≫ (𝔸(Idx f L V; X) ↘ X) = 𝟙 X :=
  AffineSpace.homOfVector_over _ _

theorem tupleSection_comm (s : ∀ i, V i) :
    tupleSection f L V s ≫ totalToParam f L V = f ≫ tuplePoint f L V s := by
  unfold totalToParam tuplePoint tupleSection AffineSpace.map
  rw [AffineSpace.comp_homOfVector, AffineSpace.comp_homOfVector]
  congr 1
  · simp
  · ext j
    simp [tupleCoords]

theorem tuplePoint_over (s : ∀ i, V i) :
    tuplePoint f L V s ≫ (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

theorem isPullback_tupleSection (s : ∀ i, V i) :
    IsPullback (tupleSection f L V s) f (totalToParam f L V) (tuplePoint f L V s) := by
  have h' : IsPullback (𝔸(Idx f L V; X) ↘ X) (totalToParam f L V)
      f (𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) :=
    (AffineSpace.isPullback_map (n := Idx f L V) f).flip
  refine IsPullback.of_right (h₁₁ := tupleSection f L V s) (h₁₂ := 𝔸(Idx f L V; X) ↘ X)
    (h₂₁ := tuplePoint f L V s) (h₂₂ := 𝔸(Idx f L V; Spec (.of k)) ↘ Spec (.of k)) ?_
    (tupleSection_comm f L V s) h'
  rw [tupleSection_over, tuplePoint_over]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem range_tupleSection (s : ∀ i, V i) (p : Spec (.of k)) :
    Set.range (tupleSection f L V s) = totalToParam f L V ⁻¹' {tuplePoint f L V s p} := by
  have h := isPullback_tupleSection f L V s
  have e' : ∀ x, tupleSection f L V s x = pullback.fst (totalToParam f L V)
      (tuplePoint f L V s) (h.isoPullback.hom x) := fun x => by
    rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_fst]
  have h2 : Set.range (tupleSection f L V s) = Set.range (pullback.fst (totalToParam f L V)
      (tuplePoint f L V s)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨h.isoPullback.hom x, (e' x).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨h.isoPullback.inv z, ?_⟩
      have : h.isoPullback.hom (h.isoPullback.inv z) = z := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      rw [e', this]
  rw [h2, Scheme.Pullback.range_fst]
  ext w
  simp only [Set.mem_preimage, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq, Subsingleton.elim q p]
  · intro hw; exact ⟨p, hw.symm⟩

theorem baseChangeToX_comp_tupleSection_rho (s : ∀ i, V i) (i : Fin r) :
    (familyOf f (V i)).baseChangeToX k ≫ tupleSection f L V s ≫ rho f L V i =
      (familyOf f (V i)).fibreParameterMap k (coords (s i)) := by
  haveI := isIso_baseChangeToX_self f (V i)
  refine AffineSpace.hom_ext ?_ fun j => ?_
  · rw [Category.assoc, Category.assoc]
    unfold rho
    rw [AffineSpace.reindex_over, tupleSection_over, Category.comp_id]
    exact ((familyOf f (V i)).fibreParameterMap_comp_parameterProjection k _).symm
  · rw [(familyOf f (V i)).fibreParameterMap_appTop_coord]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, rho, AffineSpace.reindex_appTop_coord,
      Function.comp_apply]
    unfold tupleSection
    rw [AffineSpace.homOfVector_appTop_coord, baseChangeScalar_self]
    rfl

theorem rho_tupleSection_mem_iff (s : ∀ i, V i) (i : Fin r) (x : X) :
    rho f L V i (tupleSection f L V s x) ∈ ((familyOf f (V i)).universalDivisor.support : Set _) ↔
      x ∈ locus (s i) := by
  haveI := isIso_baseChangeToX_self f (V i)
  set bc := (familyOf f (V i)).baseChangeToX k with hbc
  obtain ⟨x', rfl⟩ : ∃ x', bc x' = x := by
    refine ⟨(inv bc) x, ?_⟩
    rw [← Scheme.Hom.comp_apply]; simp
  have h1 := baseChangeToX_comp_tupleSection_rho f L V s i
  have h2 : rho f L V i (tupleSection f L V s (bc x')) =
      (familyOf f (V i)).fibreParameterMap k (coords (s i)) x' := by
    rw [← h1]; rfl
  rw [h2]
  have h3 := support_specializedDivisor f (V i) (s i)
  rw [(familyOf f (V i)).specializedDivisor_eq_comap, Scheme.IdealSheafData.support_comap] at h3
  have := congrArg (fun S => x' ∈ S) h3
  simp only [Set.mem_preimage, eq_iff_iff] at this
  exact this

/-- The bad set: tuples meeting `Z` on their common zero locus. -/
theorem tuplePoint_mem_image_iff (Z : Set X) (s : ∀ i, V i) (p : Spec (.of k)) :
    tuplePoint f L V s p ∈ totalToParam f L V '' incidence f L V Z ↔
      ¬ Disjoint (⋂ i, locus (s i)) Z := by
  constructor
  · rintro ⟨w, ⟨hwZ, hw⟩, hpw⟩
    have : w ∈ Set.range (tupleSection f L V s) := by
      rw [range_tupleSection f L V s p]; exact hpw
    obtain ⟨x, rfl⟩ := this
    have hx : (𝔸(Idx f L V; X) ↘ X) (tupleSection f L V s x) = x := by
      rw [← Scheme.Hom.comp_apply, tupleSection_over]; rfl
    rw [Set.disjoint_left]
    push Not
    refine ⟨x, ?_, ?_⟩
    · exact Set.mem_iInter.2 fun i =>
        (rho_tupleSection_mem_iff f L V s i x).1 (Set.mem_iInter.1 hw i)
    · simpa [hx] using hwZ
  · intro h
    rw [Set.not_disjoint_iff] at h
    obtain ⟨x, hx, hxZ⟩ := h
    refine ⟨tupleSection f L V s x, ⟨?_, ?_⟩, ?_⟩
    · have : (𝔸(Idx f L V; X) ↘ X) (tupleSection f L V s x) = x := by
        rw [← Scheme.Hom.comp_apply, tupleSection_over]; rfl
      simpa [this] using hxZ
    · exact Set.mem_iInter.2 fun i =>
        (rho_tupleSection_mem_iff f L V s i x).2 (Set.mem_iInter.1 hx i)
    · have : tupleSection f L V s x ∈ Set.range (tupleSection f L V s) := ⟨x, rfl⟩
      rw [range_tupleSection f L V s p] at this
      exact this

/-- There is a Zariski-open subset of the parameter space whose rational points are exactly the
tuples with `Z ∩ ⋂ Z(sᵢ) = ∅`. -/
theorem exists_isOpen_avoid [IsProper f] (Z : Set X) (hZ : IsClosed Z) :
    ∃ U : (ParamSpace f L V).Opens, ∀ (s : ∀ i, V i) (p : Spec (.of k)),
      tuplePoint f L V s p ∈ U ↔ Disjoint (⋂ i, locus (s i)) Z := by
  refine ⟨⟨(totalToParam f L V '' incidence f L V Z)ᶜ,
    ((totalToParam f L V).isClosedMap _ (isClosed_incidence f L V Z hZ)).isOpen_compl⟩, ?_⟩
  intro s p
  have := tuplePoint_mem_image_iff f L V Z s p
  show tuplePoint f L V s p ∈ (totalToParam f L V '' incidence f L V Z)ᶜ ↔ _
  rw [Set.mem_compl_iff, this, not_not]

end KLOS.Lsim.Avoid

end
