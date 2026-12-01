module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PoincareDomainL2
open Complex MeasureTheory CompactQuotientL2 HyperbolicQuotient

/-- The original Poincare series, as an element of the original fundamental-domain L² space. -/
def value {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) : DomainL2 q :=
  (PoincareGram.series_memLp_two χ n φ hφ ha hs).toLp (PoincareSeries.series χ n φ)

lemma value_ae {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    (value χ n φ hφ ha hs : UpperHalfPlane → ℂ)=ᵐ[volume.restrict (gamma0Domain q)]
      PoincareSeries.series χ n φ :=
  (PoincareGram.series_memLp_two χ n φ hφ ha hs).coeFn_toLp

/-- The Poincare series transforms by the exact same descended chi^(-2) character. -/
lemma automorphic {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    PoincareSeries.series χ n φ (g • z)=EffectiveNebentypus.character χ g*PoincareSeries.series χ n φ z :=
  EffectiveNebentypus.automorphic χ (PoincareSeries.series_smul χ n φ) g z

/-- Mathlib's inner product is conjugate-linear first, while the existing Gram is linear first. -/
theorem gram_eq_inner {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : Function.support ψ ⊆ Set.Icc c d) :
    PoincareGram.gram χ n m φ ψ=inner ℂ (value χ m ψ hψ hc hψs) (value χ n φ hφ ha hφs) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae χ n φ hφ ha hφs,value_ae χ m ψ hψ hc hψs] with z hn hm
  rw [hn,hm,RCLike.inner_apply]

end DirichletWeylBound.PoincareDomainL2
