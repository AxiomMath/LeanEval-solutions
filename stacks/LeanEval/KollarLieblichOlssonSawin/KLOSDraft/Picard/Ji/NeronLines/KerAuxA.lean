module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.KerAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.SpreadPic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict

set_option maxSynthPendingDepth 3

/-!
# Pullback square and finiteness for `T₀ ⟶ Spec R`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Polynomial
  Stacks.SheafOfModules

universe u

namespace KLOS.Ji

section

variable (k : Type u) [Field k] (n : ℕ) {U T : Scheme.{u}} (j : U ⟶ Pn k (n + 1)) (π : T ⟶ U)

theorem isPullback_gρ0 : IsPullback (gρ0 k n j π)
    (pullback.snd π (gι0 k n j) ≫ pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      specPrK (MvPolynomial (Fin n) k)) (gq k n j π) (specGen (MvPolynomial (Fin n) k)) := by
  have hS1 : IsPullback (gρ0 k n j π) (pullback.snd π (gι0 k n j))
      (pullback.snd π (gU0 k n j).ι)
      (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k))) := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback π (gU0 k n j).ι)
    · rw [gρ0_fst]
      exact IsPullback.of_hasPullback π (gι0 k n j)
    · unfold gρ0; exact pullback.lift_snd _ _ _
  have hS2 := IsPullback.of_hasPullback (gj0 k n j) (specFK (MvPolynomial (Fin n) k))
  have hS3 := isPullback_specFK (MvPolynomial (Fin n) k)
  have := (hS1.paste_vert hS2).paste_vert hS3
  simpa [gq, Category.assoc] using this

theorem quasiCompact_gq [IsOpenImmersion j] (hf : FamCurve π) : QuasiCompact (gq k n j π) := by
  have := isProper_of_isProjectiveMorphism π hf.projective
  haveI : IsNoetherianRing (CommRingCat.of (Polynomial (MvPolynomial (Fin n) k))) :=
    inferInstanceAs (IsNoetherianRing (Polynomial (MvPolynomial (Fin n) k)))
  have h1 : QuasiCompact (pullback.snd π (gU0 k n j).ι) := inferInstance
  have h2 : QuasiCompact (gj0 k n j) := inferInstance
  have h3 : QuasiCompact (specPr (MvPolynomial (Fin n) k)) := by unfold specPr; infer_instance
  unfold gq
  infer_instance

theorem quasiSeparated_gq [IsOpenImmersion j] (hf : FamCurve π) : QuasiSeparated (gq k n j π) := by
  have := isProper_of_isProjectiveMorphism π hf.projective
  have hs : IsSeparated π := inferInstance
  have hπ : QuasiSeparated π :=
    ⟨by
      have hc := hs.isClosedImmersion_diagonal
      have ha : IsAffineHom (pullback.diagonal π) := inferInstance
      exact quasiCompact_iff_forall_isAffineOpen.mpr fun _ hU ↦ (hU.preimage _).isCompact⟩
  have h1 : QuasiSeparated (pullback.snd π (gU0 k n j).ι) := inferInstance
  have h2 : QuasiSeparated (gj0 k n j) := inferInstance
  have h3 : QuasiSeparated (specPr (MvPolynomial (Fin n) k)) := by unfold specPr; infer_instance
  unfold gq
  infer_instance

end

end KLOS.Ji

end
