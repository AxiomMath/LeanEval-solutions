module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierExteriorIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRawJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierExteriorRawJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortTransverseDensityJets CarrierTransverseRemainder CarrierTransverseRawJets

/-- The literal original raw exterior density is smooth despite its noncompact v-cutoff. -/
lemma contDiff_original {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) {L : ℝ} (hL : 0≤L) (hκb : ∀v,‖κ v‖≤L)
    {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ)
    (hσ : σ^2=1) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hbt : |b|=T)
    (hpar : ∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) :
    ContDiff ℝ ∞ (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) := by
  have hh := (CarrierGlobalIntegralJets.regularity χ j l m (contDiff_weight hΨ (fun _ => 0))
    (compact_weight hΨc (fun _ => 0)) hκ hL hκb hA σ (-1) T Δ b u r₁ r₂ x a hσ
    (by norm_num) hΔ hDT hbt (fun z hz => hpar z (support_weight Ψ _ hz))).1
  rw [←weighted_original_eq] at hh
  have he : CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) (fun _ => 0)=
      original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a := by
    funext z
    simp [CompactLogMellin.weighted]
  rwa [he] at hh

/-- Genuine L1 logarithmic jet masses for the actual original exterior raw integral. -/
theorem exists_mass_bound {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (ρ : Fin 4 → ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → ∀L δ : ℝ,0≤L → 0<δ →
    (∀v,‖κ v‖≤L) → (∀v,|v|<δ → κ v=0) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ),
    σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) →
    (∫z : Space,‖iteratedFDeriv ℝ N
      (CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) ρ) z‖)≤
      C*L*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ)/(Δ*δ)^M := by
  obtain ⟨C,hC,hb⟩ := CarrierExteriorIntegralJets.exists_bound
    (contDiff_weight hΨ ρ) (compact_weight hΨc ρ) hA M N j l m
  let V : ℝ := (volume (tsupport Ψ)).toReal
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨C*(V+1),by positivity,?_⟩
  intro κ hκ L δ hL hδ hκb hκz q χ σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt hpar
  let f := CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) ρ
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted
    (contDiff_original χ j l m hΨ hΨc hκ hL hκb hA σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt hpar) ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted
    (compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a) ρ
  have hi : Integrable (fun z => ‖iteratedFDeriv ℝ N f z‖) :=
    ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hfc.iteratedFDeriv N)).norm
  let B : ℝ := C*L*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ)/(Δ*δ)^M
  have hB : 0≤B := by dsimp [B];positivity
  have hp (z : Space) : ‖iteratedFDeriv ℝ N f z‖≤B := by
    dsimp only [f]
    rw [weighted_original_eq]
    exact hb κ hκ L δ hL hδ hκb hκz χ σ (-1) T Δ b u r₁ r₂ x a hσ (by norm_num)
      hΔ hDT hbt (fun z hz => hpar z (support_weight Ψ ρ hz)) z
  have hsupp : tsupport f⊆tsupport Ψ := by
    apply closure_mono
    intro z hz h0
    exact hz (by simp [f,CompactLogMellin.weighted,original_eq,h0])
  have hz (z : Space) (hz : z∉tsupport Ψ) : ‖iteratedFDeriv ℝ N f z‖=0 := by
    have he : iteratedFDeriv ℝ N f z=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    simp [he]
  change (∫z : Space,‖iteratedFDeriv ℝ N f z‖)≤_
  calc
    _ = ∫z in tsupport Ψ,‖iteratedFDeriv ℝ N f z‖ := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫_z : Space in tsupport Ψ,B := setIntegral_mono_on hi.integrableOn
      (integrableOn_const hΨc.measure_lt_top.ne) hΨc.measurableSet (fun z _ => hp z)
    _ = V*B := by rw [setIntegral_const,smul_eq_mul];rfl
    _ ≤ (V+1)*B := by gcongr;linarith
    _ = _ := by dsimp [B];ring

end DirichletWeylBound.CarrierExteriorRawJets
