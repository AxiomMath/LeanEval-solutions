module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellFixedCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicRadialEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellLeftPrincipal
open ProductMellin AnisotropicHMellin

/-- Genuine fixed-cutoff left principal bound. Both true square-root scale factors,
the finite scalar width and physical Mellin dilations are explicit. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(K : ℝ)(hK : 1≤K)
    (c ε : ℝ)(hc : 0<c)(hc2 : c<1/2)(hε : 0<ε)(hε1 : ε≤1)(M j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀{q : ℕ}[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀L : Fin 4→ℝ,(∀i,0<L i) →
    ∀(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
    ∀Y : ℝ,1≤Y →
    let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u r R U a
    ‖AnisotropicPrincipal.principal χ L (PhysicalPrincipalAmplitude.amplitude q L (r^2) E) (fun _=>1-c) 1 Y‖≤
      C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)*
        (∏i,L i^(1-c))*(q:ℝ)^(c+ε)*Y^(1+ε) := by
  obtain ⟨Ce,hCe,he⟩ := SinhShellFixedCoefficient.exists_bound F K hK (fun _=>1-c) M 0 9 j l m
  obtain ⟨J,hJ,hJb⟩ := AnisotropicRadialEnvelope.exists_mass
  obtain ⟨Cd,hCd,hd⟩ := AnisotropicPrincipalIntegral.exists_bound c ε hc hc2 hε hε1
  refine ⟨Cd*J*Ce,by positivity,?_⟩
  intro p q iq hq χ hχ L hL σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU Y hY
  dsimp only
  let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
    χ j l m σ s T Δ b Y₁ Y₂ u r R U a
  let A := Ce*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)
  have hA : 0≤A := by dsimp [A];positivity
  have hcont := PhysicalPrincipalAmplitude.continuous q L (r^2) E (fun _=>1-c)
    (SinhShellPhysicalSpectrum.coefficient_smooth F p (fun _=>1-c) (lt_of_lt_of_le zero_lt_one hK)
      χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT]) hbt.le Y₁ Y₂ u R U hr a).continuous
  obtain ⟨hgi,hgm⟩ := hJb A hA
  have hfg (t : Space)(y : ℝ)(_hy : y∈Icc (-Y) Y) :
      ‖PhysicalPrincipalAmplitude.amplitude q L (r^2) E (verticalLine (fun _=>1-c) t) y‖≤
        AnisotropicRadialEnvelope.envelope A t := by
    rw [PhysicalPrincipalAmplitude.norm_amplitude q L hL]
    apply (le_div_iff₀ (by positivity : 0<(1+‖t‖)^9)).mpr
    simpa only [A,E,pow_zero,div_one,mul_comm] using he p χ σ s T Δ b Y₁ Y₂ u r R U a
      hσ hs hΔ hDT hbt hr hr1 hR hTr hU t y
  have hh := hd q hq χ hχ L hL _ hcont (AnisotropicRadialEnvelope.envelope A)
    (AnisotropicRadialEnvelope.nonneg hA) (J*A) 1 Y (by norm_num) hY hgi hgm hfg
  exact hh.trans_eq (by dsimp [A];ring)

end DirichletWeylBound.SinhShellLeftPrincipal
