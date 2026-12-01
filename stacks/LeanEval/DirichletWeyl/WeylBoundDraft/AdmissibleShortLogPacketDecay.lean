module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogPacketJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLogPacketDecay
open ShortPacketJoint AdmissibleShortLogPacket AdmissibleShortLogPacketDerivative ThreeVariableJetBound

/-- Actual normalized logarithmic jets decay to arbitrary order in the scaled spectral variable. -/
theorem exists_decay (M j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ p : Domain,
      ‖logJet χ j l m s T Δ b p‖ ≤ C/(1+|p.2.2|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortPacketDecay.exists_scaled_decay M j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b hs hΔ hDT hbt p
  have hΔ0 : 0<Δ := by linarith
  have hscale : Δ*|p.2.2/Δ|=|p.2.2| := by
    rw [abs_div,abs_of_pos hΔ0]
    field_simp
  rw [logJet_eq_normalized,norm_div,norm_pow,Complex.norm_of_nonneg hΔ0.le]
  apply (div_le_iff₀ (pow_pos hΔ0 j)).mpr
  have h := hb χ s T Δ b (Real.exp p.1) (Real.exp p.2.1) (p.2.2/Δ) hs hΔ hDT hbt
    (Real.exp_pos _) (Real.exp_pos _)
  rw [hscale] at h
  exact h.trans_eq (by ring)

/-- Every true full Frechet derivative retains arbitrary scaled spectral decay. -/
theorem exists_jet_decay (M n j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ p : Domain,
      ‖iteratedFDeriv ℝ n (logJet χ j l m s T Δ b) p‖ ≤ C/(1+|p.2.2|)^M := by
  induction n generalizing j l m with
  | zero => simpa only [norm_iteratedFDeriv_zero] using exists_decay M j l m
  | succ n ih =>
    obtain ⟨C₀,hC₀,h₀⟩ := ih j l m
    obtain ⟨C₁,hC₁,h₁⟩ := ih j (l+1) m
    obtain ⟨C₂,hC₂,h₂⟩ := ih j l (m+1)
    obtain ⟨C₃,hC₃,h₃⟩ := ih (j+1) l m
    refine ⟨((l:ℝ)+(m:ℝ))*C₀+C₁+C₂+C₃+1,by positivity,?_⟩
    intro q χ s T Δ b hs hΔ hDT hb p
    have hDT' : Δ ≤ T := by nlinarith
    have hf₀ := contDiff_logJet χ j l m hs hΔ hDT' hb.le
    have hf₁ := contDiff_logJet χ j (l+1) m hs hΔ hDT' hb.le
    have hf₂ := contDiff_logJet χ j l (m+1) hs hΔ hDT' hb.le
    have hf₃ := contDiff_logJet χ (j+1) l m hs hΔ hDT' hb.le
    have hfl := ((contDiff_const (c := (l:ℂ))).mul hf₀).add hf₁
    have hfm := ((contDiff_const (c := (m:ℂ))).mul hf₀).add hf₂
    have he : fderiv ℝ (logJet χ j l m s T Δ b)=fun p =>
        derivativeMap ((l:ℂ)*logJet χ j l m s T Δ b p+logJet χ j (l+1) m s T Δ b p)
          ((m:ℂ)*logJet χ j l m s T Δ b p+logJet χ j l (m+1) s T Δ b p)
          (logJet χ (j+1) l m s T Δ b p) :=
      funext (fun p => (hasFDerivAt_logJet χ j l m hs hΔ hDT' hb.le p).fderiv)
    rw [← norm_iteratedFDeriv_fderiv,he]
    have hl := norm_jet_add ((contDiff_const (c := (l:ℂ))).mul hf₀) hf₁ n p
    have hm := norm_jet_add ((contDiff_const (c := (m:ℂ))).mul hf₀) hf₂ n p
    rw [norm_jet_const_mul hf₀,Complex.norm_natCast] at hl hm
    have hl' := hl.trans (add_le_add (mul_le_mul_of_nonneg_left
      (h₀ χ s T Δ b hs hΔ hDT hb p) (Nat.cast_nonneg l)) (h₁ χ s T Δ b hs hΔ hDT hb p))
    have hm' := hm.trans (add_le_add (mul_le_mul_of_nonneg_left
      (h₀ χ s T Δ b hs hΔ hDT hb p) (Nat.cast_nonneg m)) (h₂ χ s T Δ b hs hΔ hDT hb p))
    apply (norm_jet_derivativeMap hfl hfm hf₃ n p).trans
    apply (add_le_add (add_le_add hl' hm') (h₃ χ s T Δ b hs hΔ hDT hb p)).trans
    have hpos : 0<(1+|p.2.2|)^M := by positivity
    field_simp
    nlinarith

/-- A single constant controls the true full jets through any prescribed finite order. -/
theorem exists_jet_decay_up_to (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ n ≤ N, ∀ p : Domain,
      ‖iteratedFDeriv ℝ n (logJet χ j l m s T Δ b) p‖ ≤ C/(1+|p.2.2|)^M := by
  induction N with
  | zero =>
    obtain ⟨C,hC,hb⟩ := exists_jet_decay M 0 j l m
    refine ⟨C,hC,?_⟩
    intro q χ s T Δ b hs hΔ hDT hbt n hn p
    have hn : n=0 := by omega
    subst n
    exact hb χ s T Δ b hs hΔ hDT hbt p
  | succ N ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := exists_jet_decay M (N+1) j l m
    refine ⟨C+D,by positivity,?_⟩
    intro q χ s T Δ b hs hΔ hDT hbt n hn p
    by_cases hN : n ≤ N
    · exact (hb χ s T Δ b hs hΔ hDT hbt n hN p).trans (by gcongr; linarith)
    · have hn : n=N+1 := by omega
      subst n
      exact (hd χ s T Δ b hs hΔ hDT hbt p).trans (by gcongr; linarith)

end DirichletWeylBound.AdmissibleShortLogPacketDecay
