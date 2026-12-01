module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalFiniteShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellPrincipalTruncation
open ProductMellin AnisotropicHMellin

/-- One original synthesis cutoff works for every right principal contour and every
finite scalar truncation, with exact physical phase r² and V=1. -/
theorem exists_split {P : Type*}(F : UniformLogProfileFamily P) : ∃K : ℝ,1≤K ∧
    ∀p : P,∀{q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(L : Fin 4→ℝ),(∀i,0<L i) → ∀(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u r R x U : ℝ)(a : Fin 3→ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U → x=U*r^2 →
    ∀c Y : ℝ,0<c →
    let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u r R U a
    AnisotropicPrincipalProfile.error χ
      (SinhShellPhysicalSpectrum.spectrum F p L (fun _=>1+c) χ j l m σ s T Δ b Y₁ Y₂ u r R x a) (fun _=>1+c)=
      AnisotropicPrincipal.principal χ L (PhysicalPrincipalAmplitude.amplitude q L (r^2) E) (fun _=>1+c) 1 Y+
      AnisotropicPrincipalProfile.error χ
        (PhysicalSpectrumRestriction.spectrum L E (fun _=>1+c) (r^2) (Icc (-Y) Y)ᶜ) (fun _=>1+c) := by
  obtain ⟨K,hK,hsyn⟩ := SinhShellMellinSynthesis.exists_original_synthesis F
  refine ⟨K,hK,?_⟩
  intro p q iq hq χ hχ L hL j l m σ s T Δ b Y₁ Y₂ u r R x U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU hxU c Y hc
  dsimp only
  have hU0 : 0<U := lt_of_lt_of_le zero_lt_one hU
  have hx : 0<x := by rw [hxU];positivity
  have hphase : x/U=r^2 := by rw [hxU];field_simp
  have he := SinhShellPhysicalSpectrum.spectrum_eq F p L (fun _=>1+c) K χ j l m σ s T Δ b
    Y₁ Y₂ u r R x U a (hsyn p χ j l m σ hs hΔ (by nlinarith only [hΔ,hDT]) hbt.le
      Y₁ Y₂ u R r x U a hr hr1 hx hU0 hxU)
  rw [hphase] at he
  rw [he]
  obtain ⟨hcont,hi,hslice⟩ := SinhShellFixedCoefficient.integrable F p K hK (fun _=>1+c)
    χ j l m σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU
  exact PhysicalPrincipalTruncation.split hq χ hχ L hL _ (r^2) c Y hc hcont hi (hslice (r^2))

/-- The actual full original one-carrier principal spectrum equals finite left
principal plus its literal contour remainder plus its literal omitted scalar spectrum. -/
theorem exists_decomposition {P : Type*}(F : UniformLogProfileFamily P) : ∃K : ℝ,1≤K ∧
    ∀p : P,∀{q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(L : Fin 4→ℝ),(∀i,0<L i) → ∀(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u r R x U : ℝ)(a : Fin 3→ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U → x=U*r^2 →
    ∀c Z Y : ℝ,0<c → c<1/2 → 0≤Z → 0≤Y →
    let E := SinhShellCoefficientMass.coefficient F p (PositiveIntervalCutoff.cutoff (1/K) K)
      χ j l m σ s T Δ b Y₁ Y₂ u r R U a
    let G := PhysicalPrincipalAmplitude.amplitude q L (r^2) E
    AnisotropicPrincipalProfile.error χ
      (SinhShellPhysicalSpectrum.spectrum F p L (fun _=>1+c) χ j l m σ s T Δ b Y₁ Y₂ u r R x a) (fun _=>1+c)=
      AnisotropicPrincipal.principal χ L G (fun _=>1-c) 1 Y+
      AnisotropicPrincipalShift.remainder χ L G (1-c) (1+c) Z 1 Y+
      AnisotropicPrincipalProfile.error χ
        (PhysicalSpectrumRestriction.spectrum L E (fun _=>1+c) (r^2) (Icc (-Y) Y)ᶜ) (fun _=>1+c) := by
  obtain ⟨K,hK,hsp⟩ := exists_split F
  refine ⟨K,hK,?_⟩
  intro p q iq hq χ hχ L hL j l m σ s T Δ b Y₁ Y₂ u r R x U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU hxU c Z Y hc hc2 hZ hY
  dsimp only
  rw [hsp p hq χ hχ L hL j l m σ s T Δ b Y₁ Y₂ u r R x U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU hxU c Y hc,
    SinhShellPrincipalFiniteShift.right_eq_left_add F p K hK hq χ hχ L hL j l m σ s T Δ b
      Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU c Z Y hc hc2 hZ hY]

end DirichletWeylBound.SinhShellPrincipalTruncation
