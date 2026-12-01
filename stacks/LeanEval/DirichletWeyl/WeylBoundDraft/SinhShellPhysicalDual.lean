module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPhysicalSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPhysicalDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicRadialEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellPhysicalDual
open ProductMellin GaussianTransverseChart

/-- Actual all-y nonprincipal mean for the original MINUS shell. The true physical dilation,
original spectrum and prime-field premise are retained; both small and large Tr are covered. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (c ε : ℝ)(hc : 1/2<c)(hε : 0<ε)(hε1 : ε≤1)
    {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)(hρ : ∀i,c≤ρ i)(M j l m : ℕ) :
    ∃K C R₀ : ℝ,1≤K ∧ 0<C ∧ 4≤R₀ ∧ ∀p : P,∀{q : ℕ}[NeZero q],q.IsCubeFree' →
      ∀(χ : DirichletCharacter ℂ q),χ.IsPrimitive → ∀w : (ZMod q)ˣ,
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀(σ s T Δ b Y₁ Y₂ u r R X x U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
      0<X → T/(64*Real.pi)≤X → X≤16*T → Real.exp u=X*r → 0<x → x=X*r^3*(a 0*a 1*a 2) → x=U*r^2 →
      let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
        χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      let S := SinhShellPhysicalSpectrum.spectrum F p L ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x a
      Integrable (fun z : Space 4×ℝ=>AnisotropicPhysicalKernel.kernel L E ρ (x/U) z.1 z.2*
        SignedHDual.nonprincipal χ w (AnisotropicHMellin.shift ρ z.1 z.2)) ∧
      Integrable (fun t : Space 4=>S t*SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
      ‖AnisotropicProfileError.error χ w S ρ‖≤
        C*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M*(T*r)^ε*(∏i,L i^(ρ i))*(q:ℝ)^(3/2+ε) := by
  obtain ⟨K,Ce,S₀,hK,hCe,hS₀,he⟩ := SinhShellOriginalEnvelope.exists_bound F ρ M 4 9 j l m
  obtain ⟨D,hD,hd⟩ := SinhShellScaleSupport.exists_compact_bounds F.compact
  obtain ⟨Cd,hCd,hdual⟩ := AnisotropicPhysicalDual.exists_bound hA hprime c ε hc hε hε1
  obtain ⟨J,hJ,hJb⟩ := AnisotropicRadialEnvelope.exists_mass
  refine ⟨K,Cd*J*Ce,max S₀ (8192*D),hK,by positivity,hS₀.trans (le_max_left _ _),?_⟩
  intro p q _ hq χ hχ w L hL σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hR hX hXlo hXT hex hx hxscale hUscale
  dsimp only
  have hRS : S₀≤R := (le_max_left _ _).trans hR
  have hRD : 8192*D≤R := (le_max_right _ _).trans hR
  have hR4 : 4≤R := hS₀.trans hRS
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hTr0 : 0<T*r := mul_pos hT hr
  let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
    χ j l m σ s T Δ b Y₁ Y₂ u r R U a
  have hp := he p χ σ s T Δ b Y₁ Y₂ u r R X x U a hσ hs hΔ hDT hbt hr hr1 hRS hX hXlo hXT hex hx hxscale hUscale
  have heq := SinhShellPhysicalSpectrum.spectrum_eq F p L ρ K χ j l m σ s T Δ b Y₁ Y₂ u r R x U a hp.1
  by_cases hTr : 1≤T*r
  · have hcont : Continuous (fun z : Space 4×ℝ=>E (verticalLine ρ z.1) z.2) :=
      (SinhShellPhysicalSpectrum.coefficient_smooth F p ρ (lt_of_lt_of_le zero_lt_one hK)
        χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT]) hbt.le Y₁ Y₂ u R U hr a).continuous
    let B := Ce*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r)
    have hB : 0≤B := by dsimp [B];positivity
    obtain ⟨hgi,hgm⟩ := hJb B hB
    have htail (t : Space 4)(y : ℝ) : ‖E (verticalLine ρ t) y‖≤
        AnisotropicRadialEnvelope.envelope B t/(1+|y|/(T*r))^4 :=
      AnisotropicRadialEnvelope.tail_bound hp.2 t y
    obtain ⟨hi,his,hb⟩ := hdual q hq χ hχ w ρ hρ L hL E hcont
      (AnisotropicRadialEnvelope.envelope B) (AnisotropicRadialEnvelope.nonneg hB)
      (J*B) (T*r) (x/U) hTr hgi hgm htail
    refine ⟨hi,?_,?_⟩
    · rw [heq]
      exact his
    · rw [heq]
      change ‖AnisotropicPhysicalDual.dual χ w L E ρ (x/U)‖≤_
      apply hb.trans_eq
      rw [Real.rpow_add hTr0,Real.rpow_one]
      dsimp [B]
      field_simp
  · have hUeq : U=Real.exp u*(a 0*a 1*a 2) := by
      have hr2 : r^2≠0 := pow_ne_zero 2 hr.ne'
      apply (mul_right_cancel₀ hr2)
      rw [←hUscale,hxscale,hex]
      ring
    have hno : ¬∃z : Space 4,z∈F.supportSet ∧ scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3) := by
      rintro ⟨z,hz,ha,hh⟩
      exact hTr (SinhShellScaleSupport.scales_of_support hD hRD hX hr hXT hex hUeq (hd z hz) ha hh).1
    obtain ⟨ho,hz⟩ := SinhShellResonancePacket.zero_of_no_support F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u x U hr hr1 (by linarith only [hR4]) a hno
    have hspec (t : Space 4) : SinhShellPhysicalSpectrum.spectrum F p L ρ χ j l m σ s T Δ b Y₁ Y₂ u r R x a t=0 := by
      simp only [SinhShellPhysicalSpectrum.spectrum,CompactLogMellin.transform,ho,mul_zero,integral_zero]
    have hprod : 0≤∏i,L i^(ρ i) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)
    simp only [AnisotropicPhysicalKernel.kernel,hz,hspec,AnisotropicProfileError.error,
      mul_zero,zero_mul,integral_zero,norm_zero]
    exact ⟨integrable_zero _ _ _,integrable_zero _ _ _,by positivity⟩

end DirichletWeylBound.SinhShellPhysicalDual
