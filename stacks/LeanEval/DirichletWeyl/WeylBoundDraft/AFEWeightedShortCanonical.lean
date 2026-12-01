module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAFEWeightedShort
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalShortSpectralWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowCanonical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortCanonical
open Complex MeasureTheory
open scoped ComplexConjugate

/-- True original spatial energy of the AFE-weighted NEWshort inverse. -/
theorem original_isometry {q : ℕ} (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    MeasureTheory.IntegrableOn (fun y : ℝ => ‖OriginalKLAFEWeightedShort.seed T Δ χ j x y‖^2/y^2) (Set.Ioi 0) ∧
      (∫y : ℝ in Set.Ioi 0,‖OriginalKLAFEWeightedShort.seed T Δ χ j x y‖^2/y^2)=
        (2/Real.pi^2)*(∫t : ℝ in Set.Ioi 0,‖AFEWeightedShortPacket.packet T Δ χ j x t‖^2*t*Real.sinh (Real.pi*t)) := by
  obtain ⟨hi,he⟩ := AFEWeightedShortSynthesis.isometry T Δ hΔ hT χ j hj x hx
  have hc : 0<2*Real.pi := by positivity
  exact ⟨PoincareKLSeed.integrable_energy hc _ hi,(PoincareKLSeed.energy_eq hc _).trans he⟩

/-- Literal canonical-order transform factors by the correct ordinary or exceptional AFE weight. -/
theorem transform {q : ℕ} [NeZero q] (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) {lam : ℝ} (hlam : 0<lam) :
    OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAFEWeightedShort.seed T Δ χ j x)=
      OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAdmissibleShort.seed T Δ)*
        OriginalUnifiedCubicAFE.weight χ j lam x := by
  by_cases h : 1/4≤lam
  · rw [OrdinaryMaassParameter.canonical_order h,OriginalKLAFEWeightedShort.real_transform χ j hj x hx hΔ hT,
      OriginalKLAdmissibleShort.real_transform hΔ hT]
    simp only [AFEWeightedShortPacket.packet,OriginalUnifiedCubicAFE.weight,ite_eq_left h]
  · have he : lam≤1/4 := le_of_not_ge h
    have hν : |ExceptionalMaassParameter.parameter lam|<1 :=
      (ExceptionalMaassParameter.abs_parameter_lt_half hlam he).trans (by norm_num)
    rw [ExceptionalMaassParameter.canonical_order he,OriginalKLAFEWeightedShort.exceptional_transform χ j hj x hx hΔ hT hν,
      OriginalKLAdmissibleShort.exceptional_transform hΔ hT hν]
    simp only [OriginalUnifiedCubicAFE.weight,ite_eq_right h]

/-- Both actual original seeds give the true harmonic multiplier times the two unified AFE weights. -/
theorem product {q : ℕ} [NeZero q] (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (hj : 1≤j) (hk : 1≤k) (x y : ℝ) (hx : 0<x) (hy : 0<y)
    {lam : ℝ} (hlam : 0<lam) :
    OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAFEWeightedShort.seed T Δ χ j x)*
      conj (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAFEWeightedShort.seed T Δ χ k y))=
      (OriginalShortSpectralWeight.weight T Δ lam:ℂ)*OriginalUnifiedCubicAFE.weight χ j lam x*
        OriginalUnifiedCubicAFE.weight χ k lam y := by
  rw [transform T Δ hΔ hT χ j hj x hx hlam,transform T Δ hΔ hT χ k hk y hy hlam,map_mul,AFEWeightedLowCanonical.weight_conj χ k lam hy]
  calc
    _ = (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAdmissibleShort.seed T Δ)*
        conj (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 (OriginalKLAdmissibleShort.seed T Δ)))*
          OriginalUnifiedCubicAFE.weight χ j lam x*OriginalUnifiedCubicAFE.weight χ k lam y := by ring
    _ = _ := by rw [Complex.mul_conj',←Complex.ofReal_pow,OriginalShortSpectralWeight.norm_sq T Δ hΔ hT hlam]

end DirichletWeylBound.AFEWeightedShortCanonical
