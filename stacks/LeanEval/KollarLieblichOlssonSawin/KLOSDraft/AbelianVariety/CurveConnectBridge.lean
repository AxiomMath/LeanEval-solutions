module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectGeom

set_option maxSynthPendingDepth 3

/-!
# C1: bridge between `k`-points of `Spec R` (`constPts`) and algebra maps `R →ₐ[k] k`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Descent

universe u

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- the `k`-point of `Spec R` given by an algebra map `R →ₐ[k] k`. -/
def ptOfAlgHom {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k) :
    constPts (Over.mk (specStruct k R)) k :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    simp only [Over.mk_hom, specStruct]
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp)

theorem ptEval_ptOfAlgHom {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k) :
    ptEval (ptOfAlgHom φ) = φ.toRingHom := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)
  ext x
  have h3 := congrArg (fun m => m.hom x) h
  simp only [ptEval, ptOfAlgHom, RingHom.comp_apply]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  show (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom ((Scheme.Hom.appTop
    (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x)) = _
  rw [← h3]
  simp

/-- `ptEval w` is a `k`-algebra map. -/
def ptEvalAlg {R : Type u} [CommRing R] [Algebra k R] (w : constPts (Over.mk (specStruct k R)) k) :
    R →ₐ[k] k :=
  { ptEval w with
    commutes' := fun x => by
      have hw := Over.w w
      simp only [Over.mk_hom, specStruct] at hw
      have h1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))
      have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k k))
      have h3 := congrArg (fun m => m.hom x) h1
      have h5 := congrArg (fun m => m.hom x) h2
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3 h5
      have h4 : ∀ z, (Scheme.Hom.appTop w.left).hom
          ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k R)))).hom z) =
          (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom z := by
        intro z
        rw [← hw]
        rfl
      show (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom ((Scheme.Hom.appTop w.left).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (algebraMap k R x))) = algebraMap k k x
      have h3' : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (algebraMap k R x) =
          (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k R)))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom x) := h3
      have h5' : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (algebraMap k k x) =
          (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom x) := h5
      rw [h3', h4, ← h5']
      simp }

end KLOS.AV

end
