module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.PhaseAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Multiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.GoodChain

set_option maxSynthPendingDepth 3

/-!
# Weil D2 for `N = 2^s`

`coset_phase` for `N` a power of two: `exists_goodChain_pow_two` gives a good chain `w₀` with `wordMat w₀ = g'`,
`weil_multiplier` gives the multiplier identity for `w₀`, a word-transfer hypothesis `htr` (the shape of
`wm_word_transfer`, task WORD-INDEP) moves it to the given word `w`, and `coset_phase_of_wm` finishes.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane RapidPeterssonPairing
open scoped MatrixGroups
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
  TernaryThetaRectangularVectorPhase

namespace Weil

variable {N : ℕ} [NeZero N]

/-- The multiplier identity of `weil_multiplier` for a word `w` (as in the `hWM` binder of `coset_phase_of_wm`). -/
def WMStmt (N : ℕ) [NeZero N] (b : Bool) (w : List Letter) : Prop :=
  ∀ σ : ℍ, ∃ r : ℝ, 0 < r ∧
    kapEps N w (epsOf b) * wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w.count Letter.sL) =
      r * epsOf b * (jacobiSym (wordMat w 1 1) (wordMat w 1 0).natAbs : ℂ) * zeta4 (wordMat w 1 0) *
        ((wordMat w 1 0 : ℂ) * σ + (wordMat w 1 1 : ℂ)) ^ expB b

/-- **D2 for `N = 2^s`**, modulo the word-transfer property `htr`. -/
theorem coset_phase_pow_two_of_transfer (hN : ∀ q : ℕ, q.Prime → q ∣ N → q = 2)
    (htr : ∀ (b : Bool) (w w₀ : List Letter), wordMat w = wordMat w₀ → WMStmt N b w₀ → WMStmt N b w)
    (p : ℕ) [Fact p.Prime] (h : p.Coprime (2 * N))
    (b : Bool) (c c' : Coset p) (hc1 : c ≠ .dil) (hc2 : c ≠ .shift 0)
    (hc3 : c ≠ .twist 0) (hc' : c' = Coset.act p N h ModularGroup.S c) (g' : SL(2, ℤ))
    (hg' : ∀ τ : ℍ, Coset.point p N c (ModularGroup.S • τ) = g' • Coset.point p N c' τ)
    (w : List Letter) (hw : wordMat w = g') (hpos : 0 < g' 1 0) (lam : ℂ)
    (hlam : lam = kapEps N w (epsOf b) * (Fintype.card (Residues (width N) (period N)) : ℂ))
    (τ : ℍ) :
    (weight b (TernaryThetaFourierInversion.inverted τ) : ℂ) * Coset.coeff p b c *
        wordJ N b w (Coset.point p N c' τ) * star (sFactor N b τ) * lam =
      (weight b τ : ℂ) * Coset.coeff p b c' := by
  have hcop : (g' 1 0).natAbs.Coprime (2 * N) := by
    rcases phase_data p h c c' hc1 hc2 hc3 g' hg' hpos with
      ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ <;> rw [h1]
    · simpa [Int.natAbs_pow] using h.pow_left 2
    · simpa using h
    · simpa using h
  obtain ⟨w₀, hw₀, hgc⟩ := exists_goodChain_pow_two hN g' hcop
  have key : WMStmt N b w₀ := fun σ => weil_multiplier b w₀ hgc σ
  have key' : WMStmt N b w := htr b w w₀ (hw.trans hw₀.symm) key
  refine coset_phase_of_wm p h b c c' hc1 hc2 hc3 hc' g' hg' w hw hpos lam hlam ?_ τ
  intro σ
  simpa [hw] using key' σ

end Weil
end DirichletWeylBound.POS.Equiv
