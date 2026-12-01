module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadWire

set_option maxSynthPendingDepth 3

/-!
# Zero sets of polynomials in `𝔸¹_k`

`zeroPts Fs ⊆ 𝔸¹_k` is the set of points at which one of the polynomials `f ∈ Fs ⊆ k[t]` vanishes
(the function `f(t)` is not a unit).  For a finite set of nonzero polynomials it is closed and does
not contain the generic point; it contains the rational point `a` as soon as `t - a ∈ Fs`, and the
image under `𝔸¹_K ⟶ 𝔸¹_k` of a zero of `f.map (algebraMap k K)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Polynomial

universe u

namespace KLOS.Lsim

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The points of `𝔸¹_k` at which some `f ∈ Fs` vanishes. -/
def zeroPts (Fs : Set k[X]) : Set (Line k) :=
  {x | ∃ f ∈ Fs, x ∉ (Line k).basicOpen (polyAtCoord f)}

theorem isClosed_zeroPts (Fs : Set k[X]) (hFs : Fs.Finite) : IsClosed (zeroPts Fs) := by
  have : zeroPts Fs = ⋃ f ∈ Fs, ((Line k).basicOpen (polyAtCoord f) : Set (Line k))ᶜ := by
    ext x; simp [zeroPts]
  rw [this]
  exact hFs.isClosed_biUnion fun f _ => ((Line k).basicOpen (polyAtCoord f)).isOpen.isClosed_compl

theorem polyAtCoord_ne_zero {f : k[X]} (hf : f ≠ 0) : polyAtCoord f ≠ 0 := by
  intro h
  apply hf
  have h1 := lineIso_hom_appTop_polyAtCoord f
  rw [h] at h1
  have : (Scheme.ΓSpecIso (.of k[X])).inv f = 0 := by
    have hinj : Function.Injective ((lineIso k).hom.appTop) := by
      intro a b hab
      have := congrArg ((lineIso k).inv.appTop) hab
      simpa [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop] using this
    exact hinj (by rw [h1, map_zero])
  have h2 : Function.Injective (Scheme.ΓSpecIso (.of k[X])).inv :=
    ((Scheme.ΓSpecIso (.of k[X])).commRingCatIsoToRingEquiv.symm).injective
  exact h2 (by rw [this, map_zero])

theorem genericPoint_notMem_zeroPts (Fs : Set k[X]) (h0 : ∀ f ∈ Fs, f ≠ 0) :
    genericPoint (Line k) ∉ zeroPts Fs := by
  rintro ⟨f, hf, hnot⟩
  apply hnot
  have hne : ((Line k).basicOpen (polyAtCoord f) : Set (Line k)).Nonempty := by
    by_contra hemp
    have hbot : (Line k).basicOpen (polyAtCoord f) = ⊥ := by
      rwa [Set.not_nonempty_iff_eq_empty, ← TopologicalSpace.Opens.coe_bot,
        SetLike.coe_set_eq] at hemp
    rw [basicOpen_eq_bot_iff] at hbot
    exact polyAtCoord_ne_zero (h0 f hf) hbot
  exact genericPoint_mem_of_nonempty _ hne

theorem ratLine_mem_zeroPts (a : k) (Fs : Set k[X]) (h : Polynomial.X - Polynomial.C a ∈ Fs) (s : Spec (.of k)) :
    (ratLine k a).base s ∈ zeroPts Fs := by
  refine ⟨Polynomial.X - Polynomial.C a, h, fun hmem => ?_⟩
  have h1 : s ∈ (ratLine k a) ⁻¹ᵁ (Line k).basicOpen (polyAtCoord (Polynomial.X - Polynomial.C a)) := hmem
  rw [Scheme.preimage_basicOpen_top] at h1
  have h0 : (ratLine k a).appTop (polyAtCoord (Polynomial.X - Polynomial.C a)) = 0 := by
    unfold polyAtCoord
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_sub,
      ratLine_appTop_coord]
    have h2 : (ratLine k a).appTop ((Line.toSpec k).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a))
        = algebraMapΓ (𝟙 (Spec (.of k))) a := by
      have := congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a))
        (ratLine_toSpec k a)
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      rw [show ((ratLine k a).appTop ((Line.toSpec k).appTop.hom
        ((Scheme.ΓSpecIso (.of k)).inv.hom a))) = _ from this]
      simp [algebraMapΓ]
    rw [RingHom.comp_apply, h2, sub_self]
  rw [h0, Scheme.basicOpen_zero] at h1
  exact h1

theorem lineBC_appTop_polyAtCoord (P : k[X]) :
    (lineBC k K).appTop (polyAtCoord P) = polyAtCoord (P.map (algebraMap k K)) := by
  have hnat : ∀ a : k, (KLOS.Descent.specExt k K).appTop ((Scheme.ΓSpecIso (.of k)).inv a) =
      (Scheme.ΓSpecIso (.of K)).inv (algebraMap k K a) := by
    intro a
    have h4 := congrArg (fun φ => φ.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K)))
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at h4
    exact h4.symm
  have hsq : lineBC k K ≫ Line.toSpec k = Line.toSpec K ≫ KLOS.Descent.specExt k K :=
    (lineBC_isPullback k K).w
  have hring : ((lineBC k K).appTop.hom.comp
      ((Line.toSpec k).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)) =
      ((Line.toSpec K).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom).comp (algebraMap k K) := by
    ext a
    simp only [RingHom.comp_apply]
    have h1 := congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) hsq
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
    rw [h1]
    congr 1
    exact hnat a
  unfold polyAtCoord
  rw [Polynomial.hom_eval₂ P
    ((Line.toSpec k).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    (lineBC k K).appTop.hom (AffineSpace.coord (Spec (.of k)) PUnit.unit),
    Polynomial.eval₂_map]
  rw [show (lineBC k K).appTop.hom (AffineSpace.coord (Spec (.of k)) PUnit.unit) =
    AffineSpace.coord (Spec (.of K)) PUnit.unit from AffineSpace.map_appTop_coord _ _, hring]

theorem lineBC_mem_zeroPts (P : k[X]) (Fs : Set k[X]) (h : P ∈ Fs) (z : Line K)
    (hz : z ∉ (Line K).basicOpen (polyAtCoord (P.map (algebraMap k K)))) :
    (lineBC k K).base z ∈ zeroPts Fs := by
  refine ⟨P, h, fun hmem => hz ?_⟩
  have h1 : z ∈ (lineBC k K) ⁻¹ᵁ (Line k).basicOpen (polyAtCoord P) := hmem
  rwa [Scheme.preimage_basicOpen_top, lineBC_appTop_polyAtCoord] at h1

end KLOS.Lsim

end
