module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRawJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseSpectrumCrude
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- The original compact eta=1 packet has genuine vertical Mellin decay from its finite
physical logarithmic jets, with all polynomial parameter losses and cutoff mass explicit. -/
theorem exists_bound {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) → ∀t : Space,
      (1+‖t‖)^N*‖CompactLogMellin.transform (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a)
        (ProductMellin.verticalLine ρ t)‖ ≤
        C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    CarrierTransverseRawJets.exists_mass_bound hΨ hΨc ρ v₀ v₁ hA k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  refine ⟨(1+2*Real.pi)^N*4^N*(N+1 : ℕ)*B,by positivity,?_⟩
  intro κ hκ hκc hκs q χ σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt hpar t
  have hk : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hscale : 1≤Δ*(1+|x|) := by nlinarith [abs_nonneg x]
  have hf := CarrierTransverseRawJets.contDiff_original χ j l m hΨ hκ hκc hΔ
    (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hfc := CarrierTransverseRawJets.compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a
  have hj (k : ℕ) (hkN : k≤N) :
      (∫z : Space,‖iteratedFDeriv ℝ k (CompactLogMellin.weighted
        (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) ρ) z‖) ≤
      B*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖) := by
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i κ hκ hκc hκs χ σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt hpar
    apply hh.trans
    gcongr
    exact hCB i
  have h := CompactLogMellin.vertical_bound hf hfc ρ N
    (by positivity : 0≤B*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖)) hj t
  exact h.trans_eq (by ring)

end DirichletWeylBound.CarrierTransverseSpectrumCrude
