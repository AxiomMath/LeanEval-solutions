module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogPacketDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.ThreeVariableJetBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLogPacketJets
open ShortPacketJoint AdmissibleShortLogPacket AdmissibleShortLogPacketDerivative ThreeVariableJetBound

/-- All genuine full Frechet jets are uniform in the corrected packet's natural coordinates. -/
theorem exists_bound (n j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1  → 1 ≤ Δ  → Δ ≤ T  → |b| ≤ T  → ∀ p : Domain,
      ‖iteratedFDeriv ℝ n (logJet χ j l m s T Δ b) p‖ ≤ C := by
  induction n generalizing j l m with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using AdmissibleShortLogPacket.exists_bound j l m
  | succ n ih =>
    obtain ⟨C₀,hC₀,h₀⟩ := ih j l m
    obtain ⟨C₁,hC₁,h₁⟩ := ih j (l+1) m
    obtain ⟨C₂,hC₂,h₂⟩ := ih j l (m+1)
    obtain ⟨C₃,hC₃,h₃⟩ := ih (j+1) l m
    refine ⟨((l:ℝ)+(m:ℝ))*C₀+C₁+C₂+C₃+1,by positivity,?_⟩
    intro q χ s T Δ b hs hΔ hDT hb p
    have hf₀ := contDiff_logJet χ j l m hs hΔ hDT hb
    have hf₁ := contDiff_logJet χ j (l+1) m hs hΔ hDT hb
    have hf₂ := contDiff_logJet χ j l (m+1) hs hΔ hDT hb
    have hf₃ := contDiff_logJet χ (j+1) l m hs hΔ hDT hb
    have hfl := ((contDiff_const (c := (l:ℂ))).mul hf₀).add hf₁
    have hfm := ((contDiff_const (c := (m:ℂ))).mul hf₀).add hf₂
    have he : fderiv ℝ (logJet χ j l m s T Δ b)=fun p =>
        derivativeMap ((l:ℂ)*logJet χ j l m s T Δ b p+logJet χ j (l+1) m s T Δ b p)
          ((m:ℂ)*logJet χ j l m s T Δ b p+logJet χ j l (m+1) s T Δ b p)
          (logJet χ (j+1) l m s T Δ b p) :=
      funext (fun p => (hasFDerivAt_logJet χ j l m hs hΔ hDT hb p).fderiv)
    rw [← norm_iteratedFDeriv_fderiv,he]
    have hl := norm_jet_add ((contDiff_const (c := (l:ℂ))).mul hf₀) hf₁ n p
    have hm := norm_jet_add ((contDiff_const (c := (m:ℂ))).mul hf₀) hf₂ n p
    rw [norm_jet_const_mul hf₀,Complex.norm_natCast] at hl hm
    have hl' := hl.trans (add_le_add (mul_le_mul_of_nonneg_left
      (h₀ χ s T Δ b hs hΔ hDT hb p) (Nat.cast_nonneg l)) (h₁ χ s T Δ b hs hΔ hDT hb p))
    have hm' := hm.trans (add_le_add (mul_le_mul_of_nonneg_left
      (h₀ χ s T Δ b hs hΔ hDT hb p) (Nat.cast_nonneg m)) (h₂ χ s T Δ b hs hΔ hDT hb p))
    exact (norm_jet_derivativeMap hfl hfm hf₃ n p).trans
      ((add_le_add (add_le_add hl' hm') (h₃ χ s T Δ b hs hΔ hDT hb p)).trans (by ring_nf; linarith))

/-- One true constant controls every joint derivative up to a fixed order. -/
theorem exists_bound_up_to (N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1  → 1 ≤ Δ  → Δ ≤ T  → |b| ≤ T  → ∀ n ≤ N, ∀ p : Domain,
      ‖iteratedFDeriv ℝ n (logJet χ j l m s T Δ b) p‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C,hC,hb⟩ := exists_bound 0 j l m
    refine ⟨C,hC,?_⟩
    intro q χ s T Δ b hs hΔ hDT hbt n hn p
    have hn : n=0 := by omega
    subst n
    exact hb χ s T Δ b hs hΔ hDT hbt p
  | succ N ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := exists_bound (N+1) j l m
    refine ⟨C+D,by positivity,?_⟩
    intro q χ s T Δ b hs hΔ hDT hbt n hn p
    by_cases hN : n ≤ N
    · exact (hb χ s T Δ b hs hΔ hDT hbt n hN p).trans (by linarith)
    · have hn : n=N+1 := by omega
      subst n
      exact (hd χ s T Δ b hs hΔ hDT hbt p).trans (by linarith)

/-- Actual moving-chart transport retains only the explicitly bounded chart jets. -/
theorem exists_comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1  → 1 ≤ Δ  → Δ ≤ T  → |b| ≤ T  → ∀ g : E  →  Domain, ContDiff ℝ ∞ g  → 
      ∀ x : E, ∀ D : ℝ, 1 ≤ D  → 
      (∀ i, 1 ≤ i  → i ≤ N  → ‖iteratedFDeriv ℝ i g x‖ ≤ D^i)  → 
      ‖iteratedFDeriv ℝ N (fun x => logJet χ j l m s T Δ b (g x)) x‖ ≤ C*D^N := by
  obtain ⟨C,hC,hb⟩ := exists_bound_up_to N j l m
  refine ⟨(N.factorial:ℝ)*C,by positivity,?_⟩
  intro q χ s T Δ b hs hΔ hDT hbt g hg x D _hD hd
  exact norm_iteratedFDeriv_comp_le (contDiff_logJet χ j l m hs hΔ hDT hbt) hg
    (by simp : (N:ℕ∞ω) ≤ ∞) x (C := C) (D := D)
    (fun i hi => hb χ s T Δ b hs hΔ hDT hbt i hi (g x)) hd

end DirichletWeylBound.AdmissibleShortLogPacketJets
