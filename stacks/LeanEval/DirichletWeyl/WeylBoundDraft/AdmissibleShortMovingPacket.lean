module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMovingGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortMovingPacket
open AdmissibleShortMovingGeometry AdmissibleShortLogPacket

/-- The actual corrected packet in the full moving stationary chart. -/
def packetJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ) (p : Domain) : ℂ :=
  multiplier p*logJet χ j l m s T Δ b (geometry Y₁ Y₂ p)

lemma contDiff_packetJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) (Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (packetJet χ j l m s T Δ b Y₁ Y₂) :=
  contDiff_multiplier.mul ((contDiff_logJet χ j l m hs hΔ hDT hb).comp (contDiff_geometry Y₁ Y₂))

/-- Uniform actual joint derivatives include the reciprocal-Delta and moving cosh parameters. -/
theorem exists_bound {K : Set Domain} (hK : IsCompact K) (N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b Y₁ Y₂ : ℝ),
      s^2=1  → 1 ≤ Δ  → Δ ≤ T  → |b| ≤ T  → ∀ p∈K,
      ‖iteratedFDeriv ℝ N (packetJet χ j l m s T Δ b Y₁ Y₂) p‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := CompactJetBounds.exists_jet_bound contDiff_multiplier hK N
  obtain ⟨D,hD,hd⟩ := exists_geometry_bound hK N
  obtain ⟨B,hB,hb⟩ := AdmissibleShortLogPacketJets.exists_bound_up_to N j l m
  let C := (N.factorial:ℝ)*B*D^N
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨2^N*A*C,by positivity,?_⟩
  intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt p hp
  have hf := contDiff_logJet χ j l m hs hΔ hDT hbt
  have hg := contDiff_geometry Y₁ Y₂
  have hjet (n : ℕ) (hn : n ≤ N) :
      ‖iteratedFDeriv ℝ n (fun x => logJet χ j l m s T Δ b (geometry Y₁ Y₂ x)) p‖ ≤ C := by
    have h := norm_iteratedFDeriv_comp_le hf hg (by simp : (n:ℕ∞ω) ≤ ∞) p (C := B) (D := D)
      (fun i hi => hb χ s T Δ b hs hΔ hDT hbt i (hi.trans hn) (geometry Y₁ Y₂ p))
      (fun i hi hin => hd Y₁ Y₂ i hi (hin.trans hn) p hp)
    apply h.trans
    dsimp [C]
    gcongr
  have h := FourierProfileCalculus.mul_jet_bound contDiff_multiplier (hf.comp hg)
    (by linarith : 0 ≤ A) hC.le zero_le_one N p
    (fun i hi => by simpa only [one_pow,mul_one] using ha i hi p hp)
    (fun i hi => by simpa only [one_pow,mul_one,Function.comp_def] using hjet i hi)
  change ‖iteratedFDeriv ℝ N (fun x => multiplier x*logJet χ j l m s T Δ b (geometry Y₁ Y₂ x)) p‖ ≤ _
  simpa only [one_pow,mul_one,Function.comp_def] using h

/-- Exact evaluation against the actual clipped positive spatial coordinates. -/
lemma packet_zero_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ)
    {Y₁ Y₂ : ℝ} (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (p : Domain) :
    packetJet χ 0 0 0 s T Δ b Y₁ Y₂ p =
      multiplier p*AdmissibleShortPacketMixed.envelope χ s T Δ b
        (Y₁*RescaledMinusJets.first (inverse p)) (Y₂*RescaledMinusJets.second (inverse p)) (p.2.2/Δ) := by
  rw [packetJet,logJet_eq_normalized,geometry_exp_first hY₁,geometry_exp_second hY₂]
  simp only [AdmissibleShortPacketEnvelope.normalizedJet,pow_zero,one_mul,div_one,
    geometry,base,Prod.snd_add,zero_add,AdmissibleShortPacketMixed.envelope]

end DirichletWeylBound.AdmissibleShortMovingPacket
