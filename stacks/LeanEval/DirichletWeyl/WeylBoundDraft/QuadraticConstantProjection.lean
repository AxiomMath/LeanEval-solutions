module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedConstantProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticConstantProjection
open Complex MeasureTheory Set CompactQuotientL2 QuadraticConstantVector QuadraticConstantPairing
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- Normalized orthogonal projection onto the genuine constant subspace. -/
def projection (q : ℕ) [NeZero q] : DomainL2 q →L[ℂ] DomainL2 q :=
  NormalizedConstantProjection.projection (oneVector q) (covolume q)

lemma projection_range (q : ℕ) [NeZero q] :
    (projection q).range=Submodule.span ℂ {oneVector q} :=
  NormalizedConstantProjection.range_eq (oneVector q) (covolume_pos q) (inner_self q)

lemma projection_idempotent (q : ℕ) [NeZero q] (F : DomainL2 q) :
    projection q (projection q F)=projection q F :=
  NormalizedConstantProjection.idempotent (oneVector q) (covolume_pos q) (inner_self q) F

lemma projection_poincare (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    projection q (PoincareDomainL2.value χ 0 φ hφ ha hs)=
      (moment φ/(covolume q:ℂ)) • oneVector q := by
  unfold projection
  rw [NormalizedConstantProjection.projection_apply,inner_poincare χ hχ φ hφ ha hs]

/-- The actual incomplete series with exactly its constant vector removed. -/
def subtracted (χ : DirichletCharacter ℂ q) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) : DomainL2 q :=
  PoincareDomainL2.value χ 0 φ hφ ha hs-(moment φ/(covolume q:ℂ)) • oneVector q

lemma subtracted_eq (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    subtracted χ φ hφ ha hs=PoincareDomainL2.value χ 0 φ hφ ha hs-
      projection q (PoincareDomainL2.value χ 0 (φ) hφ ha hs) := by
  rw [projection_poincare χ hχ]
  rfl

lemma orthogonal (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    inner ℂ (oneVector q) (subtracted χ φ hφ ha hs)=0 := by
  rw [subtracted_eq χ hχ]
  exact NormalizedConstantProjection.orthogonal (oneVector q) (covolume_pos q) (inner_self q) _

lemma projection_subtracted (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) :
    projection q (subtracted χ φ hφ ha hs)=0 := by
  rw [subtracted_eq χ hχ,map_sub,projection_idempotent,sub_self]

/-- Exact Gram subtraction with the original linear-first convention and its conjugation. -/
theorem gram (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (hφs : Function.support φ ⊆ Icc a b)
    (hψs : Function.support ψ ⊆ Icc c d) :
    inner ℂ (subtracted χ ψ hψ hc hψs) (subtracted χ φ hφ ha hφs)=
      PoincareGram.gram χ 0 0 φ ψ-moment φ*conj (moment ψ)/(covolume q:ℂ) := by
  rw [subtracted_eq χ hχ,subtracted_eq χ hχ]
  unfold projection
  rw [NormalizedConstantProjection.gram (oneVector q) (covolume_pos q) (inner_self q),
    inner_poincare χ hχ φ hφ ha hφs,inner_poincare χ hχ ψ hψ hc hψs,
    ←PoincareDomainL2.gram_eq_inner χ 0 0 φ ψ hφ hψ ha hc hφs hψs]

end DirichletWeylBound.QuadraticConstantProjection
