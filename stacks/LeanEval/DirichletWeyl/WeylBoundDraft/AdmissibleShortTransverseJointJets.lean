module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullPhysicalJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransverseJointChart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseJointJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart GaussianTransverseJointChart

/-- The literal Gaussian amplitude in normalized logarithmic H coordinates. -/
def body {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (p : Joint) : ℂ :=
  AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a p)

lemma contDiff_body {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ : ℝ) {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (body χ j l m σ s T Δ b u r₁ r₂ a) :=
  (AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ hs hΔ hDT hb).comp
    (contDiff_coordinates u r₁ r₂ a)

/-- Full actual joint (z,v) Gaussian jets, uniform in all logarithmic scales.
Only membership of the current normalized stationary point in a fixed compact is needed. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀p : Joint, p.2∈Icc v₀ v₁ →
      0≤u+p.1 3 → scaled a p.1∈A →
      ‖iteratedFDeriv ℝ N (body χ j l m σ s T Δ b u r₁ r₂ a) p‖ ≤
        C*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
  classical
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortFullPhysicalJets.exists_bound v₀ v₁ hA M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hsum : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  obtain ⟨D,hD,hg⟩ := GaussianTransverseJointChart.exists_bound hA N
  refine ⟨(N.factorial:ℝ)*B*D^N,by positivity,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt p hv hu ha
  have hstationary : AdmissibleShortFullLogGaussianPhysical.stationary (coordinates u r₁ r₂ a p)=scaled a p.1 := by
    ext i
    fin_cases i <;> rfl
  have houter (k : ℕ) (hk : k≤N) :
      ‖iteratedFDeriv ℝ k (AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b)
        (coordinates u r₁ r₂ a p)‖≤B*Δ^N*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M := by
    let i : Fin (N+1) := ⟨k,by omega⟩
    have hh := hb i χ σ s T Δ b hσ hs hΔ hDT hbt (coordinates u r₁ r₂ a p) hu hv
      (by simpa only [hstationary] using ha)
    change ‖iteratedFDeriv ℝ k _ _‖≤C i*Δ^k*(Real.exp (u+p.1 3))^(-3/2 : ℝ)/(1+Δ*|p.2|)^M at hh
    apply hh.trans
    gcongr
    · exact hCB i
  have hf := AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ hs hΔ
    (by nlinarith : Δ≤T) hbt.le
  have hc := contDiff_coordinates u r₁ r₂ a
  have hcomp := norm_iteratedFDeriv_comp_le hf hc (by simp : (N:ℕ∞ω)≤∞) p houter
    (fun k hk hkN => hg k hk hkN u r₁ r₂ a p ha)
  change ‖iteratedFDeriv ℝ N (body χ j l m σ s T Δ b u r₁ r₂ a) p‖≤_ at hcomp
  exact hcomp.trans_eq (by ring)

/-- Mixed v-derivatives of actual transverse jets are restrictions of the proved joint jets.
This supplies both the retained-core variation and the off-annulus remainder calculus. -/
theorem exists_mixed_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M N L j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀z : Space, ∀v : ℝ,
      v∈Icc v₀ v₁ → 0≤u+z 3 → scaled a z∈A →
      ‖iteratedFDeriv ℝ L (fun w => iteratedFDeriv ℝ N
        (fun y => body χ j l m σ s T Δ b u r₁ r₂ a (y,w)) z) v‖ ≤
        C*Δ^(N+L)*(Real.exp (u+z 3))^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_bound v₀ v₁ hA M (N+L) j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v hv hu ha
  have hf := contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a
  exact (PartialJetNorm.norm_mixed_le hf N L z v).trans
    (hb χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt (z,v) hv hu ha)

end DirichletWeylBound.AdmissibleShortTransverseJointJets
