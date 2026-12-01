module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIndependentPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullLogPacket
open AdmissibleShortFullLogGeometry AdmissibleShortLogPacket

/-- The actual corrected packet in the independent physical/scaled spectral chart. -/
def packetJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b : ℝ) (p : Domain) : ℂ :=
  multiplier p*logJet χ j l m s T Δ b (geometry p)

lemma contDiff_packetJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) :
    ContDiff ℝ ∞ (packetJet χ j l m s T Δ b) :=
  contDiff_multiplier.mul ((contDiff_logJet χ j l m hs hΔ hDT hb).comp (contDiff_geometry))

/-- Full corrected packet jets retain arbitrary decay for all w over a fixed projected compact chart. -/
theorem exists_decay {K : Set Domain} (hK : IsCompact K) (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ p, project p∈K →
      ‖iteratedFDeriv ℝ N (packetJet χ j l m s T Δ b) p‖ ≤ C/(1+|p.1.2.2|)^M := by
  obtain ⟨A,hA,ha⟩ := exists_multiplier_bound hK N
  obtain ⟨D,hD,hd⟩ := exists_geometry_bound hK N
  obtain ⟨B,hB,hb⟩ := AdmissibleShortLogPacketDecay.exists_jet_decay_up_to M N j l m
  let C := (N.factorial:ℝ)*B*D^N
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨2^N*A*C,by positivity,?_⟩
  intro q χ s T Δ b hs hΔ hDT hbt p hp
  have hDT' : Δ ≤ T := by nlinarith
  have hpos : 0<(1+|p.1.2.2|)^M := by positivity
  have hf := contDiff_logJet χ j l m hs hΔ hDT' hbt.le
  have hg := contDiff_geometry
  have hjet (n : ℕ) (hn : n ≤ N) :
      ‖iteratedFDeriv ℝ n (fun x => logJet χ j l m s T Δ b (geometry x)) p‖ ≤ C/(1+|p.1.2.2|)^M := by
    have h := norm_iteratedFDeriv_comp_le hf hg (by simp : (n:ℕ∞ω) ≤ ∞) p
      (C := B/(1+|p.1.2.2|)^M) (D := D)
      (fun i hi => by simpa only [geometry_third] using
        (hb χ s T Δ b hs hΔ hDT hbt i (hi.trans hn) (geometry p)))
      (fun i hi hin => hd i hi (hin.trans hn) p hp)
    apply h.trans
    calc
      _ = ((n.factorial:ℝ)*B*D^n)/(1+|p.1.2.2|)^M := by ring
      _ ≤ C/(1+|p.1.2.2|)^M := by dsimp [C]; gcongr
  have h := FourierProfileCalculus.mul_jet_bound contDiff_multiplier (hf.comp hg)
    (by linarith : 0 ≤ A) (div_nonneg hC.le hpos.le) zero_le_one N p
    (fun i hi => by simpa only [one_pow,mul_one] using ha i hi p hp)
    (fun i hi => by simpa only [one_pow,mul_one,Function.comp_def] using hjet i hi)
  change ‖iteratedFDeriv ℝ N (fun x => multiplier x*logJet χ j l m s T Δ b (geometry x)) p‖ ≤ _
  exact h.trans_eq (by simp only [one_pow,mul_one]; ring)

/-- Exact specialization to the already verified physical Gaussian amplitude coordinates. -/
lemma packet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (s T Δ b Y₁ Y₂ : ℝ)
    (p : AdmissibleShortIndependentGeometry.Domain) :
    packetJet χ j l m s T Δ b (p,(Real.log Y₁,Real.log Y₂))=
      AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂ p := rfl

end DirichletWeylBound.AdmissibleShortFullLogPacket
