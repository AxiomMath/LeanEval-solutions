module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseDensityJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseSharpDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseInnerEnvelope
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseTransform

/-- Arbitrary transverse decay of the actual entire F, derived from actual Gaussian
jets and the actual physical cutoff mass, with no assumed density-jet bound. -/
theorem exists_length_bound {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
      (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ),
      0<c → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) → ∀t : Space,
      (1+‖t‖)^N*‖CompactLogMellin.transform (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) (ProductMellin.verticalLine ρ t)‖ ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortTransverseDensityJets.exists_mass_bound hΨ hΨc ρ v₀ v₁ hA k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hsum : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  refine ⟨(1+2*Real.pi)^N*4^N*(N+1:ℕ)*B,by positivity,?_⟩
  intro κ hκ hκc hκs q χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt hpar t
  have hk : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hj : ∀k≤N,(∫z : Space,‖iteratedFDeriv ℝ k
      (CompactLogMellin.weighted (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) ρ) z‖)≤
      B*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
    intro k hkN
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i κ hκ hκc hκs χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt hpar
    apply hh.trans
    gcongr
    exact hCB i
  have h := CompactLogMellin.vertical_bound
    (contDiff_density χ j l m hΨ hκ hκc hc hs hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ y a)
    (compact_density χ j l m hΨc κ c σ s T Δ b u r₁ r₂ a y)
    ρ N (by positivity) hj t
  exact h.trans_eq (by ring)

/-- Arbitrary transverse decay of the actual entire F, derived from actual Gaussian
jets and the actual physical cutoff mass, with no assumed density-jet bound. -/
theorem exists_stationary_bound {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ D V : ℝ,0≤D → 0≤V → (∀v,‖κ v‖≤D) → Integrable (deriv κ) →
      (∫v : ℝ,‖deriv κ v‖)≤V →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
      (c σ s T Δ b u r₁ r₂ y r R : ℝ) (a : Fin 3 → ℝ),
      0<c → y≠0 → 0<r → r<R → R≤1 → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      tsupport κ ⊆ Icc v₀ v₁ → Function.support κ ⊆ Icc (-R) (-r) ∪ Icc r R →
      (∀v∈tsupport κ,c≤CoshResidualPhase.shape v) →
      (∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) → ∀t : Space,
      (1+‖t‖)^N*‖CompactLogMellin.transform (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) (ProductMellin.verticalLine ρ t)‖ ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(D*(1+ScaledVariationTransfer.kernelMass)+V)*R/Real.sqrt |y| := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortTransverseSharpDensity.exists_mass_bound hΨ hΨc ρ v₀ v₁ hA k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hsum : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  refine ⟨(1+2*Real.pi)^N*4^N*(N+1:ℕ)*B,by positivity,?_⟩
  intro κ hκ hκc D V hD hV hκb hiκ hvar q χ c σ s T Δ b u r₁ r₂ y r R a hc hy hr hrR hR1 hσ hs hΔ hDT hbt hκs hann hclip hpar t
  have hk := ScaledVariationTransfer.kernelMass_nonneg
  have hR : 0<R := hr.trans hrR
  have hj : ∀k≤N,(∫z : Space,‖iteratedFDeriv ℝ k
      (CompactLogMellin.weighted (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) ρ) z‖)≤
      B*(D*(1+ScaledVariationTransfer.kernelMass)+V)*Δ^N*(Real.exp u)^(-3/2 : ℝ)*R/Real.sqrt |y| := by
    intro k hkN
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i κ hκ hκc D V hD hV hκb hiκ hvar χ c σ s T Δ b u r₁ r₂ y r R a hc hy hr hrR hR1 hσ hs hΔ hDT hbt hκs hann hclip hpar
    apply hh.trans
    gcongr
    exact hCB i
  have h := CompactLogMellin.vertical_bound
    (contDiff_density χ j l m hΨ hκ hκc hc hs hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ y a)
    (compact_density χ j l m hΨc κ c σ s T Δ b u r₁ r₂ a y)
    ρ N (by positivity) hj t
  exact h.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortTransverseInnerEnvelope
