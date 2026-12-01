module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField

set_option maxSynthPendingDepth 3

/-!
# Construction of the generic line (data of leaf A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Polynomial

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k]

section construction

variable (k) (n : ℕ) {U T : Scheme.{u}} (j : U ⟶ Pn k (n + 1)) (π : T ⟶ U)

/-- The part of `U` lying in the affine chart `𝔸ⁿ⁺¹ ⊆ ℙⁿ⁺¹`. -/
def gU0 : U.Opens := j ⁻¹ᵁ (chartR k n).opensRange

/-- `U₀ ⟶ Spec k[x₁,…,x_n][X]`. -/
def gj0 : (gU0 k n j : Scheme.{u}) ⟶ Spec (CommRingCat.of (Polynomial (MvPolynomial (Fin n) k))) :=
  IsOpenImmersion.lift (chartR k n) ((gU0 k n j).ι ≫ j) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)

theorem gj0_comp : gj0 k n j ≫ chartR k n = (gU0 k n j).ι ≫ j := by
  unfold gj0; exact IsOpenImmersion.lift_fac _ _ _

instance [IsOpenImmersion j] : IsOpenImmersion (gj0 k n j) := by
  haveI : IsOpenImmersion (gj0 k n j ≫ chartR k n) := by
    rw [gj0_comp]; infer_instance
  exact IsOpenImmersion.of_comp _ (chartR k n)

theorem nonempty_gU0 [IsOpenImmersion j] [Nonempty U] : Nonempty (gU0 k n j) := by
  obtain ⟨x⟩ := ‹Nonempty U›
  obtain ⟨_, ⟨y, rfl⟩, ⟨z, hz⟩⟩ := (chartR_denseRange k n).inter_open_nonempty
    (Set.range j.base) j.isOpenEmbedding.isOpen_range ⟨_, ⟨x, rfl⟩⟩
  exact ⟨⟨y, ⟨z, hz⟩⟩⟩

/-- `U₁ = U₀ ×_{𝔸¹_R} 𝔸¹_K`. -/
abbrev gU1 : Scheme.{u} :=
  pullback (gj0 k n j) (specFK (MvPolynomial (Fin n) k))

/-- `T₁ = T ×_U U₁`. -/
abbrev gT1 : Scheme.{u} :=
  pullback π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫ (gU0 k n j).ι)

/-- `K = Frac k[x₁,…,x_n]`-coordinate: `U₁ ⟶ ℙ¹_K`. -/
def gj1 : gU1 k n j ⟶ P1 (FractionRing (MvPolynomial (Fin n) k)) :=
  pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
    chartOf (MvPolynomial.uniqueAlgEquiv (FractionRing (MvPolynomial (Fin n) k)) (Fin 1))

theorem gsetting [IsOpenImmersion j] [Nonempty U] (hf : FamCurve π) (hn : 1 ≤ 1) :
    Setting (FractionRing (MvPolynomial (Fin n) k)) (gU1 k n j) (gT1 k n j π) (gj1 k n j)
      (pullback.snd π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
        (gU0 k n j).ι)) := by
  haveI := nonempty_gU0 k n j (U := U)
  have hfam := hf.of_isPullback (IsPullback.of_hasPullback π
    (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫ (gU0 k n j).ι))
  refine ⟨?_, ?_, ?_, hfam.smooth, hfam.projective, hfam.connected⟩
  · unfold gj1
    have hoi : IsOpenImmersion (pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      chartOf (MvPolynomial.uniqueAlgEquiv (FractionRing (MvPolynomial (Fin n) k)) (Fin 1))) :=
      inferInstance
    exact hoi
  · exact nonempty_pullback_specFK _ (gj0 k n j)
  · intro hs
    unfold gj1 at hs
    have hs' : Function.Surjective ((chartOf (MvPolynomial.uniqueAlgEquiv
        (FractionRing (MvPolynomial (Fin n) k)) (Fin 1))).base ∘
        (pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k))).base) := hs
    exact chartOf_not_surjective (MvPolynomial.uniqueAlgEquiv
      (FractionRing (MvPolynomial (Fin n) k)) (Fin 1)) le_rfl (Function.Surjective.of_comp hs')

end construction

end KLOS.Ji

end
