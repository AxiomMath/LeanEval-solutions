module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistMellinEigenbasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalExceptionalSpectrumFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassStrictCentralGamma

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPositiveTwistEigenbasis
open EffectiveNebentypus AutomorphicLaplacian CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- The genuine original twisted Mellin eigenbasis has strictly positive original eigenvalues
and only finitely many indices in every bounded spectral interval. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (closedSubmodule χ)) (lam parity : ι → ℝ) (μ : ℕ → ι → ℝ),
      (∀ i, 0<lam i ∧ ∃ (hd : (e i).val ∈ Domain (character χ) (norm_character χ))
        (he : laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val),
        OriginalTwistMellinData.Data χ ⟨(e i).val,hd⟩ (lam i) he (parity i:ℂ)) ∧
      (∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
        let : Fact p.Prime := ⟨hp⟩
        ∀ i, χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ (e i).val=(μ p i:ℂ) • (e i).val) ∧
      (∀ i, parity i=1 ∨ parity i= -1) ∧
      (∀ i, OriginalReflection.operator χ (e i).val=(parity i:ℂ) • (e i).val) ∧
      ∀ L : ℝ, 0≤L → Finite {i : ι // lam i≤L} := by
  obtain ⟨ι,e,lam,parity,μ,hL,hT,hsign,hR,hfinite⟩ := OriginalTwistMellinEigenbasis.exists_basis χ hχ
  have he : ∀ i, ∃ hd : (e i).val∈Domain (character χ) (norm_character χ),
      laplacian (character χ) (norm_character χ) ⟨(e i).val,hd⟩=(lam i:ℂ) • (e i).val := by
    intro i
    obtain ⟨_,hd,hei,_⟩ := hL i
    exact ⟨hd,hei⟩
  refine ⟨ι,e,lam,parity,μ,?_,hT,hsign,hR,fun L hL =>
    OriginalExceptionalSpectrumFinite.finite_below χ e lam he hL⟩
  intro i
  obtain ⟨_,hd,hei,hdata⟩ := hL i
  refine ⟨OriginalCuspEigenvaluePositive.positive χ ⟨(e i).val,hd⟩ (lam i) hei (e i).property ?_,hd,hei,hdata⟩
  intro hz
  have hzero : e i=0 := Subtype.ext hz
  have hn := e.orthonormal.norm_eq_one i
  rw [hzero,norm_zero] at hn
  norm_num at hn

end DirichletWeylBound.OriginalPositiveTwistEigenbasis
