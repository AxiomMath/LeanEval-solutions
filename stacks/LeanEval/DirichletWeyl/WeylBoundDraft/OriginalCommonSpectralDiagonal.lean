module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeCommonBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonBesselNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCommonSpectralDiagonal
open Complex MeasureTheory Set OriginalFrickeCommonBessel
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
  {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
  (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N)
  (hinj : Set.InjOn n (s:Set κ)) (φ : ℝ→ℂ) (hφ : Continuous φ)
  {l u : ℝ} (hl : 0<l) (hu : 0≤u) (hs : Function.support φ⊆Icc l u)

include hχ hn hnN hinj hφ hu hs in
/-- The genuine selected continuous polynomial is bounded by an explicit diagonal mass
and the literal real offdiagonal Kloosterman contribution. -/
theorem bound :
    (2*Real.pi)⁻¹*(∫t:ℝ,ActualFrickeDensity.actualDensity χ t*weight φ t*
      ‖heckePolynomial χ s a n t‖^2) ≤
      HyperbolicSeedDiagonal.mass φ*(∑i∈s,‖a i‖^2)+
      (CommonBesselGeometry.offDiagonal s (fun i => a i*conj (χ (n i:ZMod q))) n φ χ
        (div_pos hl (show (0:ℝ)<N from by exact_mod_cast hN))).re := by
  have h := geometric_bound χ s a n N hN hn hnN φ hφ hl hu hs hχ
  rw [CommonBesselNorm.twisted_matrix_split χ s a n φ hn hinj N hN hl] at h
  simp only [add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at h
  exact h.trans (add_le_add (CommonBesselGeometry.twisted_mass_le s a n φ χ) le_rfl)

end DirichletWeylBound.OriginalCommonSpectralDiagonal
