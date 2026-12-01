module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEDiagonalEndpoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalShortProducer
open Complex MeasureTheory NaturalMomentComparison

/-- The exact contribution left after subtracting the genuine collision diagonal and signed residual. -/
def signedOffDiagonal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : ℂ :=
  (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)-
    (∑'p,WeightedShortAFEDiagonalBound.term T Δ χ p)-NaturalShortReduction.residual χ T Δ hΔ hT

/-- Honest remaining NEWshort estimate. The width may be chosen below any prescribed positive cap. -/
def SignedOffDiagonalBound : Prop :=
  ∀ η : ℝ,0<η → ∀ δ : ℝ,0<δ → ∀ cap : ℝ,0<cap →
    ∃ ε₀ : ℝ,0<ε₀ ∧ ε₀≤cap ∧ ε₀≤1/2 ∧ ∃ C : ℝ,0≤C ∧ ∃ K : ℝ,1≤K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ≠1 → ∀ T : ℝ,K*(q:ℝ)^δ≤T →
        ∀ hΔ : 1≤T^ε₀,∀ hT : (T^ε₀)^2≤T,
          (signedOffDiagonal χ T (T^ε₀) hΔ hT).re≤C*(q:ℝ)^η*T^(1+η)

/-- Exact algebraic separation: only the actual diagonal norm and signed remaining contribution are bounded. -/
lemma geometry_residual_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (D E : ℝ)
    (hd : ‖∑'p,WeightedShortAFEDiagonalBound.term T Δ χ p‖≤D)
    (he : (signedOffDiagonal χ T Δ hΔ hT).re≤E) :
    ((∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)-
      NaturalShortReduction.residual χ T Δ hΔ hT).re≤D+E := by
  have h:=(Complex.re_le_norm _).trans hd
  simp only [signedOffDiagonal,Complex.sub_re] at he ⊢
  linarith

/-- The proved diagonal and the explicit signed offdiagonal estimate supply the exact NEWshort producer. -/
theorem short_of_signed_offdiagonal
    (hs : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ B : OriginalCubicSpectralBasis.Basis χ,∀ k,0≤(B.central k).re)
    (hR : SignedOffDiagonalBound) : NaturalMomentEndpoint.ShortTestBound := by
  intro η hη δ hδ
  obtain ⟨emax,hemax,hehalf,D,hD,hd⟩:=WeightedShortAFEDiagonalEndpoint.exists_uniform_width_bound η hη
  obtain ⟨e,he,hem,he2,E,hE,K,hK,hr⟩:=hR η hη δ hδ emax hemax
  refine ⟨e,he,he2,(4*Real.pi)*(D+E),by positivity,K,hK,?_⟩
  intro q hq inst χ hp hn T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by have hqδ:=Real.one_le_rpow hq1 hδ.le; nlinarith
  have hT0 : 0<T:=zero_lt_one.trans_le hT1
  have hΔ : 1≤T^e:=Real.one_le_rpow hT1 he.le
  have hD2 : (T^e)^2≤T := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (show e*(2:ℝ)≤1 by linarith)).trans_eq (Real.rpow_one T)
  obtain ⟨hsum,hdiag⟩:=hd e he hem q χ T hT1
  have hgeom:=geometry_residual_le χ T (T^e) hΔ hD2 (D*(q:ℝ)^η*T^(1+η))
    (E*(q:ℝ)^η*T^(1+η)) ((norm_tsum_le_tsum_norm hsum).trans hdiag) (hr q hq χ hp hn T hT hΔ hD2)
  obtain ⟨B⟩:=OriginalCubicSpectralBasis.nonempty χ hp
  obtain ⟨hi,hm⟩:=NaturalShortReduction.tested_bound χ T (T^e) hΔ hD2 hp hn B (hs q χ hp B)
    (D*(q:ℝ)^η*T^(1+η)+E*(q:ℝ)^η*T^(1+η)) (by positivity) hgeom
  refine ⟨hi,hm.trans_eq ?_⟩
  ring

end DirichletWeylBound.NaturalShortProducer
