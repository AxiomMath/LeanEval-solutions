module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ResiduePhaseDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicRatioCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SpatialResiduePhaseDecay
open Complex Real MeasureTheory Set ProductMellin PrincipalResidueStrata CubicPhaseMellin
open scoped ContDiff

/-- True spatial jets of order m+N+2 control arbitrary phase decay on nonempty strata. -/
theorem exists_bound (m N : ℕ) (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : Space 4 → ℂ, ContDiff ℝ ∞ G → Function.support G ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → (∀ j ≤ m+N+2, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      ∀ (P : ℝ) (σ : Fin 4 → ℝ) (S : Finset (Fin 4)), 1 ≤ |P| → S.Nonempty → realParts S σ ∈ K →
      ∀ y : Remaining S, |P|^N*(1+‖imaginary S y‖)^m*‖mellin (fun x => phase P x*G x) (line S σ y)‖ ≤ C*B := by
  obtain ⟨u₀,u₁,η,E₀,hu,_hE₀,hη,hηs,hone,_he₀⟩ := CubicRatioCutoff.exists_cutoff a b ha hab
  obtain ⟨E,hE,hjet⟩ := CompactJetBounds.exists_jet_bound (ExponentialPhaseMellin.contDiff_logAmplitude hη)
    (isCompact_Icc (a := u₀) (b := u₁)) N
  obtain ⟨D,hD,hscalar⟩ := ExponentialPhaseLowerTail.exists_spectrum_weighted_bound N hu
  obtain ⟨V,hV,hbare⟩ := MellinSpatialJets.exists_vertical_bound a b ha hK (m+N+2)
  obtain ⟨R,hR,htrace⟩ := ResiduePhaseDecay.exists_bound m
  refine ⟨R*V*(D*E),by positivity,?_⟩
  intro G hG hs B hB hb P σ S hP hS hσ y
  have hsp := hscalar η hη hηs P E hP (by linarith) (by
    intro j hj u hu'
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hjet j hj u hu')
  have h := htrace hG.continuous ha hs hη (Real.exp_pos _) hηs
    (fun x hx => hone x (hs hx)) P N σ S hS (V*B) (D*E) (by positivity) (by positivity)
    hsp (hbare G hG hs B hB hb _ hσ) y
  convert h using 1; ring

/-- Exact anisotropic scaling retains every true residue real-part scale power. -/
theorem exists_scaled_bound (m N : ℕ) (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Fin 4 → ℝ), (∀ i, 0 < L i) →
      ∀ G : Space 4 → ℂ, ContDiff ℝ ∞ G → Function.support G ⊆ box a b →
      ∀ B : ℝ, 0 ≤ B → (∀ j ≤ m+N+2, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      ∀ (P : ℝ) (σ : Fin 4 → ℝ) (S : Finset (Fin 4)),
      1 ≤ |P*CubicPhaseScaling.ratioScale L| → S.Nonempty → realParts S σ ∈ K →
      ∀ y : Remaining S,
      |P*CubicPhaseScaling.ratioScale L|^N*(1+‖imaginary S y‖)^m*
        ‖mellin (fun x => phase P x*MellinScaling.dilate L G x) (line S σ y)‖ ≤
          C*B*(∏ i, L i^(realParts S σ i)) := by
  obtain ⟨C,hC,hbnd⟩ := exists_bound m N a b ha hab hK
  refine ⟨C,hC,?_⟩
  intro L hL G hG hs B hB hb P σ S hP hS hσ y
  have h := hbnd G hG hs B hB hb (P*CubicPhaseScaling.ratioScale L) σ S hP hS hσ y
  rw [CubicPhaseScaling.phase_mul_dilate L hL P G]
  change _*‖verticalSpectrum (MellinScaling.dilate L _) (realParts S σ) (imaginary S y)‖ ≤ _
  rw [MellinScaling.norm_vertical_dilate L hL]
  have hp : 0 ≤ ∏ i, L i^(realParts S σ i) := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hp)
  simp only [verticalSpectrum, line]
  ring

end DirichletWeylBound.SpatialResiduePhaseDecay
