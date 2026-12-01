module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellFixedCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMixedJointIntegrable
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellPrincipalFiniteShift
open ProductMellin AnisotropicHMellin

/-- The literal fixed-cutoff MINUS coefficient admits the exact finite principal
shift. The small-y pole term and every horizontal/vertical boundary remain in remainder. -/
lemma right_eq_left_add {P : Type*}(F : UniformLogProfileFamily P)(p : P)(K : ℝ)(hK : 1≤K)
    {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (L : Fin 4→ℝ)(hL : ∀i,0<L i)(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ)
    (hσ : σ^2=1)(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ^2≤T)(hbt : |b|=T)(hr : 0<r)
    (hr1 : r≤1/2)(hR : 4≤R)(hTr : 1≤T*r)(hU : 1≤U)
    (c Z Y : ℝ)(hc : 0<c)(hc2 : c<1/2)(hZ : 0≤Z)(hY : 0≤Y) :
    let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u r R U a
    let G := PhysicalPrincipalAmplitude.amplitude q L (r^2) E
    AnisotropicPrincipal.principal χ L G (fun _=>1+c) 1 Y=
      AnisotropicPrincipal.principal χ L G (fun _=>1-c) 1 Y+
      AnisotropicPrincipalShift.remainder χ L G (1-c) (1+c) Z 1 Y := by
  dsimp only
  let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
    χ j l m σ s T Δ b Y₁ Y₂ u r R U a
  let G := PhysicalPrincipalAmplitude.amplitude q L (r^2) E
  have hΔT : Δ≤T := by nlinarith only [hΔ,hDT]
  have hcont (ρ : Fin 4→ℝ) : Continuous (fun p : Space×ℝ=>G (verticalLine ρ p.1) p.2) :=
    PhysicalPrincipalAmplitude.continuous q L (r^2) E ρ
      (SinhShellPhysicalSpectrum.coefficient_smooth F p ρ (lt_of_lt_of_le zero_lt_one hK)
        χ j l m σ hs hΔ hΔT hbt.le Y₁ Y₂ u R U hr a).continuous
  have hhol (z : Fin 4→ℂ)(y : ℝ)(i : Fin 4) :
      DifferentiableAt ℂ (fun w=>G (Function.update z i w) y) (z i) :=
    PhysicalPrincipalAmplitude.differentiableAt_coordinate q L (r^2) E z y i
      ((SinhShellCoefficientEntire.differentiable_update F p _ χ j l m σ hs hΔ hΔT hbt.le
        Y₁ Y₂ u R U hr a z y i) (z i))
  have hi (n : ℕ)(_hn : n≤4) : Integrable (fun p : Space×ℝ=>
      AnisotropicPrincipalCoordinate.integrand χ L G p.2 (AnisotropicPrincipalProduct.line (1-c) (1+c) n) p.1)
      (AnisotropicHExchange.measure Y) := by
    let ρ := AnisotropicPrincipalProduct.line (1-c) (1+c) n
    obtain ⟨C,hC,hb⟩ := SinhShellFixedCoefficient.exists_bound F K hK ρ 0 0 13 j l m
    let B := C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^0/Real.sqrt U/Real.sqrt (T*r)
    have hB : 0≤B := by dsimp [B];positivity
    apply PrincipalMixedJointIntegrable.integrable hq χ hχ hc hc2 L hL G ρ
      (AnisotropicPrincipalErrorIntegral.line_mixed c n) (hcont ρ) B Y hB hY
    intro t y
    change (1+‖t‖)^13*‖PhysicalPrincipalAmplitude.amplitude q L (r^2) E (verticalLine ρ t) y‖≤B
    rw [PhysicalPrincipalAmplitude.norm_amplitude q L hL]
    simpa only [B,E,pow_zero,div_one] using hb p χ σ s T Δ b Y₁ Y₂ u r R U a
      hσ hs hΔ hDT hbt hr hr1 hR hTr hU t y
  exact (AnisotropicPrincipalShift.principal_eq_shift_add_remainder hq χ hχ L G
    (by linarith only [hc2]) (by linarith only [hc]) hZ 1 Y
    (fun y _ _ z _ i=>hhol z y i) hi).2

end DirichletWeylBound.SinhShellPrincipalFiniteShift
