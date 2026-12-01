module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Dominant
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.LocalData
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Pole

set_option maxSynthPendingDepth 3

/-!
# S1: dominance of `g` on a component with a pole
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial TopologicalSpace

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))

/-- The structure map `k → Γ(C, ⊤)`. -/
def kTop : k →+* Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ fC.appTop).hom

theorem evalF_C (U : C.Opens) (f : Γ(C, U)) (a : k) :
    evalF fC U f (Polynomial.C a) = C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (kTop fC a) := by
  simp [evalF, algGamma, kTop, RingHom.algebraMap_toAlgebra]

variable (M : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 M]

theorem dominant_aux {D : Scheme.{u}} [IsIntegral D] [NoetherianSpace D] (i : D ⟶ C) (xc : D)
    (t0 t1 : Γ(M, ⊤)) (f : Γ(C, nvOpen M t1))
    (hf : resU (nvOpen M t1) t0 = f • resU (nvOpen M t1) t1)
    (p : C) (hcp : i xc ⤳ p) (hp0 : p ∈ Stacks.Ample.nonvanishingLocus M t0)
    (hp1 : p ∉ Stacks.Ample.nonvanishingLocus M t1)
    (hc : i xc ∈ Stacks.Ample.nonvanishingLocus M t1) :
    IsDominant (morphismRestrict i (nvOpen M t1) ≫ gAt fC (nvOpen M t1) f) := by
  apply isDominant_yg fC i (nvOpen M t1) f xc hc
  intro q hq0 hzero
  obtain ⟨a, b, ha, hb, hrel⟩ := local_data M t0 t1 f hf p (i xc) hcp hp0 hp1 hc
  let ρR : k →+* C.presheaf.stalk p := (C.presheaf.germ ⊤ p (Opens.mem_top p)).hom.comp (kTop fC)
  let τ : C.presheaf.stalk p →+* D.presheaf.stalk xc :=
    (i.stalkMap xc).hom.comp (C.presheaf.stalkSpecializes hcp).hom
  let F : D.presheaf.stalk xc := (i.stalkMap xc).hom
    ((C.presheaf.germ (nvOpen M t1) (i xc) hc).hom f)
  refine pole_contra ρR (τ.comp ρR) τ rfl a b ?_ hb F ?_ q hq0 ?_
  · exact (IsLocalRing.mem_maximalIdeal _).not.2 (by simpa using ha)
  · simp only [τ, RingHom.comp_apply, F]
    rw [hrel, map_mul]
  · have hE : Polynomial.eval₂RingHom (τ.comp ρR) F =
        ((D.presheaf.germ (i ⁻¹ᵁ nvOpen M t1) xc hc).hom.comp
          ((i.app (nvOpen M t1)).hom.comp (evalF fC (nvOpen M t1) f))) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [evalF_C]
        simp only [τ, ρR, RingHom.comp_apply]
        rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
        rw [← TopCat.Presheaf.germ_res_apply C.presheaf
          (homOfLE (le_top : nvOpen M t1 ≤ ⊤)) (i xc) hc (kTop fC a)]
        exact Scheme.Hom.germ_stalkMap_apply i (nvOpen M t1) xc hc _
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have : evalF fC (nvOpen M t1) f Polynomial.X = f := by simp [evalF]
        rw [this]
        exact Scheme.Hom.germ_stalkMap_apply i (nvOpen M t1) xc hc f
    have := congrArg (fun φ => φ q) hE
    simp only [Polynomial.coe_eval₂RingHom, RingHom.comp_apply] at this
    rw [this]
    exact hzero

end KLOS.S893
end
