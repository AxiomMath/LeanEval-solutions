module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base

set_option maxSynthPendingDepth 3

/-!
# Points of `Γ` over the rational points of `𝔸¹_K`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

/-- Every point `x` of the member `C_u` is the image of a point of `Γ` lying over the rational point
`u` of `𝔸¹_K`. -/
theorem exists_graphPt_over (u : K) (x : S)
    (hx : x ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS)) :
    ∃ w : graphZ L s₀ s₁, ∃ q : Spec (.of K),
      (graphToLine L s₀ s₁ gS).base w = (ratLine K u).base q := by
  set g : Spec (S.residueField x) ⟶ S := S.fromSpecResidueField x with hg
  set c : Γ(Spec (S.residueField x), ⊤) := algebraMapΓ (g ≫ gS) u with hc
  set φ : Spec (S.residueField x) ⟶ 𝔸(PUnit.{u+1}; S) :=
    AffineSpace.homOfVector g (fun _ => c) with hφ
  obtain ⟨s⟩ : Nonempty (Spec (S.residueField x)) := inferInstance
  set z : 𝔸(PUnit.{u+1}; S) := φ.base s with hz
  have hzx : lineToBase S z = x := by
    have : φ ≫ lineToBase S = g := AffineSpace.homOfVector_over _ _
    have h2 := congrArg (fun f => f.base s) this
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at h2
    rw [hz]
    erw [h2]
    exact Scheme.fromSpecResidueField_apply x s
  set FS : Γ(𝔸(PUnit.{u+1}; S), ⊤) := AffineSpace.coord S PUnit.unit -
      (lineToBase S).appTop.hom (algebraMapΓ gS u) with hFS
  have hφl : φ ≫ lineToBase S = g := AffineSpace.homOfVector_over _ _
  have hφF : φ.appTop.hom FS = 0 := by
    have h3 := congrArg (fun f => f.appTop.hom ((algebraMapΓ gS u))) hφl
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h3
    have h4 : φ.appTop.hom (AffineSpace.coord S PUnit.unit) = c :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    rw [hFS, map_sub, h4, h3, sub_eq_zero, hc, algebraMapΓ]
    rfl
  have hFz : z ∉ 𝔸(PUnit.{u+1}; S).basicOpen FS := by
    have h1 := Scheme.Γevaluation_naturality_apply φ s FS
    have h2 : φ.residueFieldMap s ((𝔸(PUnit.{u+1}; S)).Γevaluation (φ.base s) FS) = 0 := by
      rw [h1]
      show (Spec (S.residueField x)).Γevaluation s (φ.appTop FS) = 0
      rw [show φ.appTop FS = φ.appTop.hom FS from rfl, hφF, map_zero]
    have h3 : (𝔸(PUnit.{u+1}; S)).Γevaluation (φ.base s) FS = 0 := by
      have := (φ.residueFieldMap s).hom.injective (h2.trans (map_zero _).symm)
      exact this
    exact ((𝔸(PUnit.{u+1}; S)).evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) z trivial FS).mp h3
  have hsec : graphSec L s₀ s₁ = resSec (lineToBase S) L (pencilSec L s₀ s₁ u gS) +
      FS • resSec (lineToBase S) L s₁ := by
    rw [pencilSec, resSec_add', resSec_smul, hFS, sub_smul, graphSec]
    abel
  have hz3 : z ∈ zeroSetOf ((Scheme.Modules.pullback (lineToBase S)).obj L)
      (graphSec L s₀ s₁) := by
    intro h
    rw [hsec] at h
    rcases Stacks.Ample.nonvanishingLocus_add_subset _ _ _ h with h' | h'
    · have := preimage_nv_resSec' (lineToBase S) L (pencilSec L s₀ s₁ u gS)
      rw [← this] at h'
      have h'' : x ∈ Stacks.Ample.nonvanishingLocus L (pencilSec L s₀ s₁ u gS) := by
        simpa [hzx] using h'
      exact hx h''
    · rw [Stacks.Ample.nonvanishingLocus_smul] at h'
      exact hFz h'.1
  rw [← range_zeroSchemeOfSection] at hz3
  obtain ⟨w, hw⟩ := hz3
  refine ⟨w, ?_⟩
  apply exists_ratLine_of_notMem_basicOpen u
  intro h
  apply hFz
  have h6 : (AffineSpace.map PUnit.{u+1} gS).base z ∈
      (Line K).basicOpen (AffineSpace.coord (Spec (.of K)) PUnit.unit -
        (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) := by
    have : (graphToLine L s₀ s₁ gS).base w = (AffineSpace.map PUnit.{u+1} gS).base z := by
      rw [← hw]; rfl
    rw [← this]; exact h
  have h7 : AffineSpace.map PUnit.{u+1} gS ⁻¹ᵁ (Line K).basicOpen
      (AffineSpace.coord (Spec (.of K)) PUnit.unit -
        (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)) =
      𝔸(PUnit.{u+1}; S).basicOpen FS := by
    rw [Scheme.preimage_basicOpen, hFS]
    congr 1
    exact map_appTop_coord_sub gS u
  rw [← h7]
  exact h6

/-- The function `t - u` on `𝔸¹_K`. -/
def lineSubConst (K : Type u) [Field K] (u : K) : Γ(Line K, ⊤) :=
  AffineSpace.coord (Spec (.of K)) PUnit.unit -
    (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u)

theorem ratLine_appTop_lineSubConst (u : K) : (ratLine K u).appTop.hom (lineSubConst K u) = 0 := by
  rw [lineSubConst, map_sub, ratLine_appTop_coord, sub_eq_zero]
  have h3 := congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom u))
    (ratLine_toSpec K u)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h3
  exact h3.symm

theorem evaluation_ratLine_lineSubConst (u : K) (q : Spec (.of K)) :
    (Line K).Γevaluation ((ratLine K u).base q) (lineSubConst K u) = 0 := by
  have h1 := Scheme.Γevaluation_naturality_apply (ratLine K u) q (lineSubConst K u)
  have h2 : (Spec (.of K)).Γevaluation q ((ratLine K u).appTop (lineSubConst K u)) = 0 := by
    rw [show (ratLine K u).appTop (lineSubConst K u) = (ratLine K u).appTop.hom (lineSubConst K u)
      from rfl, ratLine_appTop_lineSubConst, map_zero]
  rw [h2] at h1
  exact ((ratLine K u).residueFieldMap q).hom.injective (h1.trans (map_zero _).symm)

theorem ratLine_base_ne {u v : K} (huv : u ≠ v) (q q' : Spec (.of K)) :
    (ratLine K u).base q ≠ (ratLine K v).base q' := by
  intro h
  have e1 := evaluation_ratLine_lineSubConst u q
  have e2 := evaluation_ratLine_lineSubConst v q'
  rw [← h] at e2
  have e3 : (Line K).Γevaluation ((ratLine K u).base q) (lineSubConst K u - lineSubConst K v) = 0 := by
    rw [map_sub, e1, e2, sub_zero]
  have hu : IsUnit (lineSubConst K u - lineSubConst K v) := by
    have : lineSubConst K u - lineSubConst K v =
        (Line.toSpec K).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom (v - u)) := by
      rw [lineSubConst, lineSubConst, map_sub, map_sub]; abel
    rw [this]
    refine IsUnit.map _ (IsUnit.map _ ?_)
    exact (sub_ne_zero.mpr huv.symm).isUnit
  have := (hu.map ((Line K).Γevaluation ((ratLine K u).base q)).hom).ne_zero
  exact this e3

/-- A closed irreducible subset of `𝔸¹_K` containing two distinct points is everything. -/
theorem eq_univ_of_closed_irreducible_two_points {R : Set (Line K)} (hc : IsClosed R)
    (hi : IsIrreducible R) {a b : Line K} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    R = Set.univ := by
  set η := hi.genericPoint with hηdef
  have hcl : closure {η} = R := (hi.isGenericPoint_genericPoint hc).def
  have hnc : ¬ IsClosed ({η} : Set (Line K)) := by
    intro h
    rw [h.closure_eq] at hcl
    have h1 : a = η := by rw [← hcl] at ha; exact ha
    have h2 : b = η := by rw [← hcl] at hb; exact hb
    exact hab (h1.trans h2.symm)
  let e : Line K ≃ₜ PrimeSpectrum K[X] := Scheme.homeoOfIso (lineIso K)
  have hnc' : ¬ IsClosed ({e η} : Set (PrimeSpectrum K[X])) := by
    intro h
    apply hnc
    have := h.preimage e.continuous
    simpa [Set.preimage, e.injective.eq_iff] using this
  have hP : e η = ⊥ := by
    by_contra hne
    apply hnc'
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have hne' : (e η).asIdeal ≠ ⊥ := fun h => hne (PrimeSpectrum.ext h)
    exact Ideal.IsPrime.isMaximal inferInstance hne'
  rw [Set.eq_univ_iff_forall]
  intro y
  rw [← hcl]
  have : η ⤳ y := by
    rw [← e.isInducing.specializes_iff, hP]
    exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  exact specializes_iff_mem_closure.mp this

/-- `Γ ⟶ 𝔸¹_K` is proper (copy of `graphToLine_isProper`, to avoid an import cycle). -/
theorem graphToLine_isProper_aux (hS : NPVar S K gS) : IsProper (graphToLine L s₀ s₁ gS) := by
  haveI : IsProper gS := hS.isProper
  haveI : IsProper (AffineSpace.map PUnit.{u+1} gS) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).flip ‹IsProper gS›
  unfold graphToLine
  infer_instance

end KLOS.Lsim

end
