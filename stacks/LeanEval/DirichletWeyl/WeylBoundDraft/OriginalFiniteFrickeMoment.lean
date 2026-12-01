module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteCubicMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCompactCubicMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFiniteFrickeMoment
open Complex MeasureTheory Set OriginalCubicSpectralBasis OriginalCubicSpectralBasis.Basis
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
variable (b : Basis χ)

/-- The original selected-channel Plancherel factor, as in the proved common-seed Gram identity. -/
def continuousScale : ℂ := ((2*Real.pi)⁻¹:ℝ)

/-- Finite actual cusp contribution plus compact actual selected Fricke contribution. -/
def moment (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (A B : ℝ) (W : ℝ → ℂ) : ℂ :=
  OriginalFiniteCubicMoment.moment b L hL w+
    continuousScale*(∫t in Icc A B,W t*(FrickeOrientedMoment.naturalSixth χ t:ℂ))

/-- The full combined arithmetic term, retaining the actual reflected Eisenstein orientation. -/
def seriesTerm (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (A B : ℝ) (W : ℝ → ℂ)
    (p : EisensteinAFE.CubicIndex q) : ℂ :=
  OriginalFiniteCubicMoment.seriesTerm b L hL w p+
    continuousScale*(∫t in Icc A B,W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*
      EisensteinAFE.cubicTerm χ (-t) p)

/-- The combined four-index series is absolutely convergent, with no uniform-in-cutoff assertion. -/
lemma summable_norm (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (A B : ℝ) (W : ℝ → ℂ)
    (hW : ContinuousOn W (Icc A B)) :
    Summable (fun p => ‖seriesTerm b L hL w A B W p‖) := by
  have hd := OriginalFiniteCubicMoment.summable_norm_series b L hL w
  have hc := (FrickeCompactCubicMoment.hasSum_integral χ A B W hW).summable.norm
  have hs := hd.add (hc.mul_left ‖continuousScale‖)
  apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ hs
  intro p
  simpa only [seriesTerm,norm_mul] using norm_add_le
    (OriginalFiniteCubicMoment.seriesTerm b L hL w p)
    (continuousScale*(∫t in Icc A B,W t*(ActualFrickeDensity.actualDensity χ t:ℂ)*
      EisensteinAFE.cubicTerm χ (-t) p))

/-- Exact finite-cusp plus compact-Fricke cubic identity in the original measure normalization. -/
theorem moment_eq_four_tsum (hχ : χ.IsPrimitive) (hne : χ≠1)
    (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (A B : ℝ) (W : ℝ → ℂ)
    (hW : ContinuousOn W (Icc A B)) :
    moment b L hL w A B W=4*∑'p,seriesTerm b L hL w A B W p := by
  have hd := (OriginalFiniteCubicMoment.summable_norm_series b L hL w).of_norm
  have hc := (FrickeCompactCubicMoment.hasSum_integral χ A B W hW).summable
  unfold moment seriesTerm
  rw [hd.tsum_add (hc.mul_left continuousScale),tsum_mul_left,
    OriginalFiniteCubicMoment.moment_eq_four_tsum b hχ L hL w,
    FrickeCompactCubicMoment.integral_eq_four_tsum χ A B W hW hχ hne]
  ring

/-- The same identity explicitly lists the four positive arithmetic indices and coprimality. -/
theorem moment_eq_four_series (hχ : χ.IsPrimitive) (hne : χ≠1)
    (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (A B : ℝ) (W : ℝ → ℂ)
    (hW : ContinuousOn W (Icc A B)) :
    moment b L hL w A B W=4*∑'d : {d : ℕ+ // d.val.Coprime q},
      ∑'n1 : ℕ+,∑'n2 : ℕ+,∑'n3 : ℕ+,seriesTerm b L hL w A B W (d,n1,n2,n3) := by
  have hs := (summable_norm b L hL w A B W hW).of_norm
  rw [moment_eq_four_tsum b hχ hne L hL w A B W hW,hs.tsum_prod]
  simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod]

/-- The raw first-Fourier multiplier is exactly the one in the proved common-seed cusp Gram. -/
lemma common_seed_multiplier {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ)
    (φ : ℝ → ℂ) (i : b.ι) :
    (OriginalCuspCommonGram.cuspTerm χ s a n φ b.e b.lam b.hd b.he i:ℂ)=
      OriginalFiniteCubicMoment.multiplier b
        (fun lam => (‖OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1 φ‖^2:ℝ)) i*
      (‖OriginalCuspCommonCoefficient.polynomial χ (b.vector i) (b.lam i) (b.he i) s a n‖^2:ℝ) := by
  simp only [OriginalCuspCommonGram.cuspTerm,OriginalFiniteCubicMoment.multiplier,
    Complex.ofReal_mul,vector]

/-- An actual basis exists for every primitive nonprincipal character and supplies all finite
cusp-plus-compact-Fricke identities and absolute convergence, with Laws on that same basis. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ≠1) :
    ∃ b : Basis χ,
      (∀i,OriginalHeckeNormalization.Laws χ (b.vector i) (b.lam i) (b.he i) (fun p => b.μ p i)) ∧
      ∀ (L : ℝ) (hL : 0≤L) (w : ℝ → ℂ) (A B : ℝ) (W : ℝ → ℂ),
        ContinuousOn W (Icc A B) →
        Summable (fun p => ‖seriesTerm b L hL w A B W p‖) ∧
        moment b L hL w A B W=4*∑'d : {d : ℕ+ // d.val.Coprime q},
          ∑'n1 : ℕ+,∑'n2 : ℕ+,∑'n3 : ℕ+,seriesTerm b L hL w A B W (d,n1,n2,n3) := by
  obtain ⟨b⟩ := OriginalCubicSpectralBasis.nonempty χ hχ
  exact ⟨b,b.laws,fun L hL w A B W hW =>
    ⟨summable_norm b L hL w A B W hW,moment_eq_four_series b hχ hne L hL w A B W hW⟩⟩

end DirichletWeylBound.OriginalFiniteFrickeMoment
