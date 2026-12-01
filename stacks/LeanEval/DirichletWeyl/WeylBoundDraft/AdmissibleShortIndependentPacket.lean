module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIndependentGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortIndependentPacket
open AdmissibleShortIndependentGeometry AdmissibleShortLogPacket

/-- The actual corrected packet in the independent physical/scaled spectral chart. -/
def packetJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ) (p : Domain) : ℂ :=
  multiplier p*logJet χ j l m s T Δ b (geometry Y₁ Y₂ p)

lemma contDiff_packetJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) (Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (packetJet χ j l m s T Δ b Y₁ Y₂) :=
  contDiff_multiplier.mul ((contDiff_logJet χ j l m hs hΔ hDT hb).comp (contDiff_geometry Y₁ Y₂))

/-- Full corrected packet jets retain arbitrary decay for all w over a fixed projected compact chart. -/
theorem exists_decay {K : Set Domain} (hK : IsCompact K) (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ p, project p∈K →
      ‖iteratedFDeriv ℝ N (packetJet χ j l m s T Δ b Y₁ Y₂) p‖ ≤ C/(1+|p.2.2|)^M := by
  obtain ⟨A,hA,ha⟩ := exists_multiplier_bound_project hK N
  obtain ⟨D,hD,hd⟩ := exists_geometry_bound_project hK N
  obtain ⟨B,hB,hb⟩ := AdmissibleShortLogPacketDecay.exists_jet_decay_up_to M N j l m
  let C := (N.factorial:ℝ)*B*D^N
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨2^N*A*C,by positivity,?_⟩
  intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt p hp
  have hDT' : Δ ≤ T := by nlinarith
  have hpos : 0<(1+|p.2.2|)^M := by positivity
  have hf := contDiff_logJet χ j l m hs hΔ hDT' hbt.le
  have hg := contDiff_geometry Y₁ Y₂
  have hjet (n : ℕ) (hn : n ≤ N) :
      ‖iteratedFDeriv ℝ n (fun x => logJet χ j l m s T Δ b (geometry Y₁ Y₂ x)) p‖ ≤ C/(1+|p.2.2|)^M := by
    have h := norm_iteratedFDeriv_comp_le hf hg (by simp : (n:ℕ∞ω) ≤ ∞) p
      (C := B/(1+|p.2.2|)^M) (D := D)
      (fun i hi => by simpa only [geometry,base,Prod.snd_add,zero_add] using
        (hb χ s T Δ b hs hΔ hDT hbt i (hi.trans hn) (geometry Y₁ Y₂ p)))
      (fun i hi hin => hd Y₁ Y₂ i hi (hin.trans hn) p hp)
    apply h.trans
    calc
      _ = ((n.factorial:ℝ)*B*D^n)/(1+|p.2.2|)^M := by ring
      _ ≤ C/(1+|p.2.2|)^M := by dsimp [C]; gcongr
  have h := FourierProfileCalculus.mul_jet_bound contDiff_multiplier (hf.comp hg)
    (by linarith : 0 ≤ A) (div_nonneg hC.le hpos.le) zero_le_one N p
    (fun i hi => by simpa only [one_pow,mul_one] using ha i hi p hp)
    (fun i hi => by simpa only [one_pow,mul_one,Function.comp_def] using hjet i hi)
  change ‖iteratedFDeriv ℝ N (fun x => multiplier x*logJet χ j l m s T Δ b (geometry Y₁ Y₂ x)) p‖ ≤ _
  exact h.trans_eq (by simp only [one_pow,mul_one]; ring)

/-- Exact evaluation against the actual clipped positive spatial coordinates. -/
lemma packet_zero_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ)
    {Y₁ Y₂ : ℝ} (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (p : Domain) :
    packetJet χ 0 0 0 s T Δ b Y₁ Y₂ p =
      multiplier p*AdmissibleShortPacketMixed.envelope χ s T Δ b
        (Y₁*RescaledMinusJets.first (inverse p)) (Y₂*RescaledMinusJets.second (inverse p)) (p.2.2/Δ) := by
  rw [packetJet,logJet_eq_normalized,geometry_exp_first hY₁,geometry_exp_second hY₂]
  simp only [AdmissibleShortPacketEnvelope.normalizedJet,pow_zero,one_mul,div_one,
    geometry,base,Prod.snd_add,zero_add,AdmissibleShortPacketMixed.envelope]

end DirichletWeylBound.AdmissibleShortIndependentPacket
