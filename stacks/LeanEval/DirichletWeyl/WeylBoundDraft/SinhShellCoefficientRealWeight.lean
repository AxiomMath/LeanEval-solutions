module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileCompactMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped FourierTransform
namespace DirichletWeylBound.SinhShellCoefficientRealWeight
open ProductMellin

lemma mellin {P : Type*}(F : UniformLogProfileFamily P)
    (S : Set (Fin 4→ℝ))(hS : IsCompact S)(p : P)(ρ : S)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R y : ℝ)(a : Fin 3→ℝ)(t : Space 4) :
    SinhShellBroadMellinMass.mellin (UniformLogProfileCompactMultiplier.realWeight F S hS) (p,ρ)
      χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine 0 t) y=
    SinhShellBroadMellinMass.mellin F p χ j l m σ s T Δ b Y₁ Y₂ u r R a (verticalLine ρ t) y := by
  unfold SinhShellBroadMellinMass.mellin
  rw [CompactLogMellin.transform_verticalLine,CompactLogMellin.transform_verticalLine]
  apply congrArg (fun g : Space 4→ℂ=>𝓕 g ((2*Real.pi)⁻¹ • t))
  funext z
  simp only [CompactLogMellin.weighted]
  rw [UniformLogProfileCompactMultiplier.realWeight_value]
  simp only [CompactLogMellin.weighted,Pi.zero_apply,zero_mul,Finset.sum_const_zero,neg_zero,
    Real.exp_zero,one_smul,Complex.real_smul]
  ring

lemma coefficient {P : Type*}(F : UniformLogProfileFamily P)
    (S : Set (Fin 4→ℝ))(hS : IsCompact S)(p : P)(ρ : S)(η : ℝ→ℂ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R U y : ℝ)(a : Fin 3→ℝ)(t : Space 4) :
    SinhShellCoefficientMass.coefficient (UniformLogProfileCompactMultiplier.realWeight F S hS) (p,ρ)
      η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine 0 t) y=
    SinhShellCoefficientMass.coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ t) y := by
  unfold SinhShellCoefficientMass.coefficient
  rw [mellin]

end DirichletWeylBound.SinhShellCoefficientRealWeight
