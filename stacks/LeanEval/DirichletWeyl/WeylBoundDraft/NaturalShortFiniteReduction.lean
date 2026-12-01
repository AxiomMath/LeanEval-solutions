module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortProducer
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEOffDiagonalTails

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalShortFiniteReduction
open Complex MeasureTheory NaturalMomentComparison WeightedShortAFEOffDiagonalTails

/-- The actual finite H and zero families, with the genuine spectral remainder subtracted. -/
def main {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ)
    (hΔ : 1≤Δ) (hT : Δ^2≤T) (M : ℕ) : ℂ :=
  zeroPart T Δ χ false M+hPart T Δ χ false M+
    zeroPart T Δ χ true M+hPart T Δ χ true M-NaturalShortReduction.residual χ T Δ hΔ hT

/-- Both actual finite-restriction errors remain in the exact signed identity. -/
lemma signed_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (M : ℕ) :
    NaturalShortProducer.signedOffDiagonal χ T Δ hΔ hT=
      main χ T Δ hΔ hT M+remainder T Δ χ false M+remainder T Δ χ true M := by
  rw [NaturalShortProducer.signedOffDiagonal,geometry_H_identity T Δ χ hp hΔ hT M]
  unfold main
  ring

/-- Honest remaining estimate for the actual finite H/zero families and signed spectral remainder. -/
def MainBound (M : ℕ) : Prop :=
  ∀ η : ℝ,0<η → ∀ δ : ℝ,0<δ → ∀ cap : ℝ,0<cap →
    ∃ ε₀ : ℝ,0<ε₀ ∧ ε₀≤cap ∧ ε₀≤1/2 ∧ ∃ C : ℝ,0≤C ∧ ∃ K : ℝ,1≤K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ≠1 → ∀ T : ℝ,K*(q:ℝ)^δ≤T →
        ∀ hΔ : 1≤T^ε₀,∀ hT : (T^ε₀)^2≤T,
          (main χ T (T^ε₀) hΔ hT M).re≤C*(q:ℝ)^η*T^(1+η)

/-- The already-proved true truncation errors cost only a uniform constant. -/
theorem signed_of_main (hmain : MainBound 0) : NaturalShortProducer.SignedOffDiagonalBound := by
  obtain ⟨A,hA,hrem⟩:=exists_remainder_bound 0
  intro η hη δ hδ cap hcap
  obtain ⟨e,he,hecap,hehalf,C,hC,K,hK,hm⟩:=hmain η hη δ hδ cap hcap
  refine ⟨e,he,hecap,hehalf,C+2*A,by positivity,max K 2,hK.trans (le_max_left _ _),?_⟩
  intro q hq inst χ hp hn T hT hΔ hD2
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hqd : 1≤(q:ℝ)^δ:=Real.one_le_rpow hq1 hδ.le
  have hT2 : 2≤T := by have hK2:=le_max_right K 2; nlinarith
  have hT1 : 1≤T:=by linarith
  have hQ2 : 2≤(q:ℝ)*T:=by nlinarith
  have hb:=hm q hq χ hp hn T
    ((mul_le_mul_of_nonneg_right (le_max_left K 2) (by positivity)).trans hT) hΔ hD2
  have hr (b : Bool) : (remainder T (T^e) χ b 0).re≤A := by
    apply (Complex.re_le_norm _).trans
    simpa only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one] using hrem q χ T (T^e) hΔ hD2 hQ2 b
  have hprod : 1≤(q:ℝ)^η*T^(1+η) := by
    have hqη:=Real.one_le_rpow hq1 hη.le
    have hTp:=Real.one_le_rpow hT1 (show 0≤1+η by linarith)
    nlinarith
  rw [signed_identity χ hp T (T^e) hΔ hD2 0,Complex.add_re,Complex.add_re]
  calc
    _≤C*(q:ℝ)^η*T^(1+η)+2*A := by linarith [hr false,hr true]
    _≤(C+2*A)*(q:ℝ)^η*T^(1+η) := by nlinarith

end DirichletWeylBound.NaturalShortFiniteReduction
