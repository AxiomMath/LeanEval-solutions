module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransversePhaseJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedJointJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseAmplitudeJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart

/-- Actual residual-phase amplitude, with a fixed transverse cutoff and the physical Gaussian. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ)
    (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (v : ℝ) (z : Space) : ℂ :=
  CarrierTransversePhaseJets.phase σ x v z*
    AdmissibleShortLocalizedJointJets.localized χ j l m G σ s T Δ b u r₁ r₂ a (z,v)

lemma contDiff_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (σ : ℝ) {s T Δ b : ℝ}
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun p : Space×ℝ => amplitude χ j l m G σ s T Δ b u r₁ r₂ x a p.2 p.1) :=
  (CarrierTransversePhaseJets.contDiff_joint_phase σ x).mul
    ((hG.comp contDiff_fst).mul
      (AdmissibleShortTransverseJointJets.contDiff_body χ j l m σ hs hΔ hDT hb u r₁ r₂ a))

lemma tsupport_subset {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ)
    (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (v : ℝ) :
    tsupport (amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v) ⊆ tsupport G := by
  have he : amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v=
      (fun z => G z*(CarrierTransversePhaseJets.phase σ x v z*
        AdmissibleShortTransverseJointJets.body χ j l m σ s T Δ b u r₁ r₂ a (z,v))) := by
    funext z
    unfold amplitude AdmissibleShortLocalizedJointJets.localized
    ring
  rw [he]
  exact tsupport_mul_subset_left

/-- The actual residual-phase transverse jets have a finite polynomial frequency loss,
while retaining both the original spatial saving and Gaussian spectral decay. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ x : ℝ)
    (a : Fin 3 → ℝ), σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀v∈Icc v₀ v₁,∀z : Space,
    ‖iteratedFDeriv ℝ N (amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v) z‖≤
      C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M := by
  classical
  obtain ⟨D,hD,hphase⟩ := CarrierTransversePhaseJets.exists_bound hGc v₀ v₁ N
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortLocalizedJointJets.exists_bound hG hGc v₀ v₁ hA M k.val j l m
  let B : ℝ := 1+∑k,C k
  have hB : 0<B := by
    have hh : 0≤∑k,C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [B]
    linarith
  have hCB (k : Fin (N+1)) : C k≤B := by
    have hh : C k≤∑i,C i := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ k)
    dsimp [B]
    linarith
  refine ⟨2^N*D*B,by positivity,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar v hv z
  have hΔ0 : 0<Δ := by linarith
  have hscale₁ : 1+|x|≤Δ*(1+|x|) := by nlinarith [abs_nonneg x]
  have hscale₂ : Δ≤Δ*(1+|x|) := by nlinarith [abs_nonneg x]
  have hlocal : ContDiff ℝ ∞ (AdmissibleShortLocalizedJointJets.localized χ j l m G σ s T Δ b u r₁ r₂ a) :=
    (hG.comp contDiff_fst).mul
      (AdmissibleShortTransverseJointJets.contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a)
  have hf := (CarrierTransversePhaseJets.contDiff_joint_phase σ x).comp (contDiff_id.prodMk (contDiff_const (c := v)))
  have hg := hlocal.comp (contDiff_id.prodMk (contDiff_const (c := v)))
  by_cases hz : z∈tsupport G
  · have hp (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (CarrierTransversePhaseJets.phase σ x v) z‖≤D*(Δ*(1+|x|))^k := by
      exact (hphase σ x v hσ hv k hk z hz).trans (by gcongr)
    have hbody (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (fun z => AdmissibleShortLocalizedJointJets.localized χ j l m G σ s T Δ b u r₁ r₂ a (z,v)) z‖≤
          (B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M)*(Δ*(1+|x|))^k := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      have hh := (PartialJetNorm.norm_slice_le hlocal k z v).trans
        (hb i χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt (z,v) hv hpar)
      apply hh.trans
      calc
        _ ≤ B*(Δ*(1+|x|))^k*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M := by gcongr;exact hCB i
        _ = _ := by ring
    have hh := FourierProfileCalculus.mul_jet_bound hf hg hD.le
      (by positivity : 0≤B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M)
      (by positivity : 0≤Δ*(1+|x|)) N z hp hbody
    exact hh.trans_eq (by ring)
  · have hzero : iteratedFDeriv ℝ N (amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v) z=0 := by
      by_contra hn
      exact hz (tsupport_subset χ j l m G σ s T Δ b u r₁ r₂ x a v (support_iteratedFDeriv_subset N hn))
    rw [hzero,norm_zero]
    positivity

end DirichletWeylBound.CarrierTransverseAmplitudeJets
