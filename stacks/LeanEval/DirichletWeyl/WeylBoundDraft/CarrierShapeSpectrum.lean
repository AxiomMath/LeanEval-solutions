module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShapeRawJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierShapeSpectrum
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- The original compact eta=1 packet has genuine vertical Mellin decay from its finite
physical logarithmic jets, with all polynomial parameter losses and cutoff mass explicit. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    (ρ : Fin 4 → ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ)(W : ℝ),0≤W → (∀v∈Function.support κ,|x| *CoshResidualPhase.shape v≤W) →
      σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) → ∀t : Space,
      (1+‖t‖)^N*‖CompactLogMellin.transform (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a)
        (ProductMellin.verticalLine ρ t)‖ ≤
        C*(1+W)^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    CarrierShapeRawJets.exists_mass_bound F ρ hA k.val j l m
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
  intro p κ hκ hκc q χ σ T Δ b u r₁ r₂ x a W hW hphase hσ hΔ hDT hbt hpar t
  have hΨ := F.smooth p
  have hΨc := F.compact_value p
  have hk : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hscale : 1≤1+W := by linarith
  have hf := CarrierTransverseRawJets.contDiff_original χ j l m hΨ hκ hκc hΔ
    (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hfc := CarrierTransverseRawJets.compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a
  have hj (k : ℕ) (hkN : k≤N) :
      (∫z : Space,‖iteratedFDeriv ℝ k (CompactLogMellin.weighted
        (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) ρ) z‖) ≤
      B*(1+W)^N*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖) := by
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i p κ hκ hκc χ σ T Δ b u r₁ r₂ x a W hW hphase hσ hΔ hDT hbt hpar
    apply hh.trans
    gcongr
    exact hCB i
  have h := CompactLogMellin.vertical_bound hf hfc ρ N
    (by positivity : 0≤B*(1+W)^N*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖)) hj t
  exact h.trans_eq (by ring)

end DirichletWeylBound.CarrierShapeSpectrum
