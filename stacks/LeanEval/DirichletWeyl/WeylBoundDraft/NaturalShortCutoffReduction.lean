module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortFiniteReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortZeroCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalShortCutoffReduction
open Complex WeightedShortAFEOffDiagonalTails

/-- The remaining actual nonzero family retains the signed spectral residual. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ)
    (hΔ : 1≤Δ) (hT : Δ^2≤T) (M : ℕ) : ℂ :=
  hPart T Δ χ false M+hPart T Δ χ true M-NaturalShortReduction.residual χ T Δ hΔ hT

/-- Exact remaining analytic input after the full actual zero family has been bounded. -/
def Bound (M : ℕ) : Prop :=
  ∀ η : ℝ,0<η → ∀ δ : ℝ,0<δ → ∀ cap : ℝ,0<cap →
    ∃ ε₀ : ℝ,0<ε₀ ∧ ε₀≤cap ∧ ε₀≤1/2 ∧ ∃ C : ℝ,0≤C ∧ ∃ K : ℝ,1≤K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ≠1 → ∀ T : ℝ,K*(q:ℝ)^δ≤T →
        ∀ hΔ : 1≤T^ε₀,∀ hT : (T^ε₀)^2≤T,
          (value χ T (T^ε₀) hΔ hT M).re≤C*(q:ℝ)^η*T^(1+η)

lemma main_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ)
    (hΔ : 1≤Δ) (hT : Δ^2≤T) (M : ℕ) :
    NaturalShortFiniteReduction.main χ T Δ hΔ hT M =
      value χ T Δ hΔ hT M + zeroPart T Δ χ false M+zeroPart T Δ χ true M := by
  unfold NaturalShortFiniteReduction.main value
  ring

/-- Full zero-frequency arithmetic is discharged. The same fixed width is used
for both genuine H and zero contributions, with thresholds combined afterwards. -/
theorem main_of_H (M : ℕ) (hH : Bound M) : NaturalShortFiniteReduction.MainBound M := by
  intro η hη δ hδ cap hcap
  obtain ⟨em,hem,hemcap,hemhalf,hzero⟩ := WeightedShortZeroCutoff.below_cap M η δ cap hη hδ hcap
  obtain ⟨e,he,hecap,hehalf,C,hC,K,hK,hb⟩ := hH η hη δ hδ em hem
  obtain ⟨Z,J,hZ,hJ,hz⟩ := hzero e he hecap
  refine ⟨e,he,hecap.trans hemcap,hehalf,C+Z,add_nonneg hC hZ,max K J,
    hK.trans (le_max_left _ _),?_⟩
  intro q hq inst χ hp hn T hT hΔ hD
  have hqδ : 0 ≤ (q:ℝ)^δ := by positivity
  have htK : K*(q:ℝ)^δ ≤ T :=
    (mul_le_mul_of_nonneg_right (le_max_left K J) hqδ).trans hT
  have htJ : J*(q:ℝ)^δ ≤ T :=
    (mul_le_mul_of_nonneg_right (le_max_right K J) hqδ).trans hT
  have hh := hb q hq χ hp hn T htK hΔ hD
  have hzz := hz q hq χ hp T htJ
  simp only [Fintype.sum_bool] at hzz
  rw [main_eq,Complex.add_re,Complex.add_re]
  calc
    _ ≤ C*(q:ℝ)^η*T^(1+η)+
        (‖zeroPart T (T^e) χ false M‖+‖zeroPart T (T^e) χ true M‖) := by
      linarith [Complex.re_le_norm (zeroPart T (T^e) χ false M),
        Complex.re_le_norm (zeroPart T (T^e) χ true M)]
    _ ≤ C*(q:ℝ)^η*T^(1+η)+Z*(q:ℝ)^η*T^(1+η) := by linarith
    _ = _ := by ring

/-- Any fixed cutoff gives the original signed off-diagonal producer; Q^(-M)<=1. -/
theorem signed_of_main (M : ℕ) (hmain : NaturalShortFiniteReduction.MainBound M) : NaturalShortProducer.SignedOffDiagonalBound := by
  obtain ⟨A,hA,hrem⟩:=exists_remainder_bound M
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
  have hr (b : Bool) : (remainder T (T^e) χ b M).re≤A := by
    apply (Complex.re_le_norm _).trans
    have hr := hrem q χ T (T^e) hΔ hD2 hQ2 b
    apply hr.trans
    apply mul_le_of_le_one_right hA.le
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg M))
  have hprod : 1≤(q:ℝ)^η*T^(1+η) := by
    have hqη:=Real.one_le_rpow hq1 hη.le
    have hTp:=Real.one_le_rpow hT1 (show 0≤1+η by linarith)
    nlinarith
  rw [NaturalShortFiniteReduction.signed_identity χ hp T (T^e) hΔ hD2 M,Complex.add_re,Complex.add_re]
  calc
    _≤C*(q:ℝ)^η*T^(1+η)+2*A := by linarith [hr false,hr true]
    _≤(C+2*A)*(q:ℝ)^η*T^(1+η) := by nlinarith

/-- Actual H estimate at a chosen cutoff, with genuine spectral residual retained. -/
theorem signed_of_H (M : ℕ) (hH : Bound M) : NaturalShortProducer.SignedOffDiagonalBound :=
  signed_of_main M (main_of_H M hH)

end DirichletWeylBound.NaturalShortCutoffReduction
