module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseAmplitudeJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShapePhaseJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformLocalizedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierShapeAmplitudeJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseAmplitudeJets

/-- Genuine Gaussian transverse jets retain the residual quadratic factor at every v. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ x : ℝ)
    (a : Fin 3 → ℝ), σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) → ∀v : ℝ,∀z : Space,
    ‖iteratedFDeriv ℝ N (amplitude χ j l m (F.value p) σ s T Δ b u r₁ r₂ x a v) z‖≤
      C*(1+|x| *CoshResidualPhase.shape v)^N*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M := by
  classical
  obtain ⟨D,hD,hphase⟩ := CarrierShapePhaseJets.exists_bound F.compact N
  choose C hC hb using fun k : Fin (N+1) =>
    AdmissibleShortUniformLocalizedJets.exists_global_bound F hA M k.val j l m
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
  intro p q χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar v z
  have hvshape := CoshResidualPhase.shape_nonneg v
  have hG := F.smooth p
  have hlocal : ContDiff ℝ ∞ (AdmissibleShortLocalizedJointJets.localized χ j l m (F.value p) σ s T Δ b u r₁ r₂ a) :=
    (hG.comp contDiff_fst).mul
      (AdmissibleShortTransverseJointJets.contDiff_body χ j l m σ hs hΔ (by nlinarith : Δ≤T) hbt.le u r₁ r₂ a)
  have hf := (CarrierTransversePhaseJets.contDiff_joint_phase σ x).comp (contDiff_id.prodMk (contDiff_const (c := v)))
  have hg := hlocal.comp (contDiff_id.prodMk (contDiff_const (c := v)))
  by_cases hz : z∈tsupport (F.value p)
  · have hp (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (CarrierTransversePhaseJets.phase σ x v) z‖≤D*(1+|x| *CoshResidualPhase.shape v)^k := by
      exact (hphase σ x v hσ k hk z (F.support p hz)).trans (by gcongr)
    have hbody (k : ℕ) (hk : k≤N) :
        ‖iteratedFDeriv ℝ k (fun z => AdmissibleShortLocalizedJointJets.localized χ j l m (F.value p) σ s T Δ b u r₁ r₂ a (z,v)) z‖≤
          (B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M)*(1+|x| *CoshResidualPhase.shape v)^k := by
      let i : Fin (N+1) := ⟨k,by omega⟩
      have hh := hb i p χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v hpar
      apply hh.trans
      calc
        _ ≤ B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M := by gcongr;exact hCB i
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [mul_nonneg (abs_nonneg x) hvshape]))
    have hh := FourierProfileCalculus.mul_jet_bound hf hg hD.le
      (by positivity : 0≤B*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^M)
      (by positivity : 0≤1+|x| *CoshResidualPhase.shape v) N z hp hbody
    exact hh.trans_eq (by ring)
  · have hzero : iteratedFDeriv ℝ N (amplitude χ j l m (F.value p) σ s T Δ b u r₁ r₂ x a v) z=0 := by
      by_contra hn
      exact hz (tsupport_subset χ j l m (F.value p) σ s T Δ b u r₁ r₂ x a v (support_iteratedFDeriv_subset N hn))
    rw [hzero,norm_zero]
    positivity

end DirichletWeylBound.CarrierShapeAmplitudeJets
