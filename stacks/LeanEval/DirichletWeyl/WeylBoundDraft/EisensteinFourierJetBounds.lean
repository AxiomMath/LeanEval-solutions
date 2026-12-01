module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselSpatialJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinFrequencyAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinFourierJetBounds

open Complex EisensteinSpatialKernel FourierBesselSpatialJets EisensteinFrequencyAmplitude
open EisensteinCoefficientUniform EisensteinNonzeroQuotient BesselKSpatialJets

/-- The six literal nonzero Fourier jets, with zero mode omitted at every derivative order. -/
def termJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ)
    (j : Fin 6) (p : Plane) : ℂ :=
  if n = 0 then 0 else amplitude χ n s*modeJet n (s-1/2) j p

/-- The value jet agrees with the previously defined actual continued Fourier summand. -/
theorem termJet_zero_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (s : ℂ) (p : Plane) (hp : 0 < p.2) :
    termJet χ n s 0 p = nonzeroTerm χ n s p := by
  by_cases hn : n = 0
  · simp [termJet,nonzeroTerm,hn]
  · simp only [termJet,nonzeroTerm,ite_eq_right hn]
    change amplitude χ n s*(PoincareFourier.phase ((n : ℝ)*p.1)*radial (s-1/2) (frequency n) p.2) = _
    rw [radial_eq _ _ hp,coefficientExtension_factor]
    unfold amplitude frequency
    ring

/-- A compact spectral bound extends uniformly to every real spatial derivative through order two. -/
theorem compact_jet_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hpre : ContinuousOn (prefactor χ) K)
    {a b : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, ∀ s∈K, ∀ p : Plane,
      p.2∈Set.Icc a b → ∀ j : Fin 6,
      ‖termJet χ n s j p‖ ≤ D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
  obtain ⟨D,hD,k,hA⟩ := compact_amplitude_bound χ hK hpre
  obtain ⟨R,hR⟩ := hK.bddAbove_image (show ContinuousOn (fun s : ℂ => |(s-1/2).re|) K by fun_prop)
  obtain ⟨C,hC,hmode⟩ := uniform_mode_jets (b := b) ha R
  refine ⟨D*C,by positivity,k+4,?_⟩
  intro n s hs p hp j
  by_cases hn : n = 0
  · simp only [termJet,hn,ite_true,norm_zero]
    positivity
  · rw [termJet,ite_eq_right hn,norm_mul]
    calc
      _ ≤ (D*|(n : ℝ)|^k)*(C*|(n : ℝ)|^4*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) :=
        mul_le_mul (hA n hn s hs) (hmode n hn (s-1/2) (hR ⟨s,hs,rfl⟩) p hp j)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring

/-- One summable signed-index majorant controls all six derivatives at once. -/
theorem compact_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hpre : ContinuousOn (prefactor χ) K)
    {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ n s, s∈K → ∀ p : Plane,
      p.2∈Set.Icc a b → ∀ j : Fin 6, ‖termJet χ n s j p‖ ≤ M n := by
  obtain ⟨D,hD,k,hbound⟩ := compact_jet_bound χ hK hpre ha
  refine ⟨fun n => D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|),?_,hbound⟩
  simpa only [mul_assoc] using (BesselKFourierDecay.summable_int_pow_mul_exp k
    (by positivity : 0 < Real.pi*a)).mul_left D

/-- Compact spatial control holds for every fixed complex parameter, without a spectral limit. -/
theorem compact_spatial_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) {K : Set Plane} (hK : IsCompact K) (hKs : ∀ p∈K, 0 < p.2) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ n p, p∈K → ∀ j : Fin 6, ‖termJet χ n s j p‖ ≤ M n := by
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨r,hr,hmax⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    change ∀ v∈K, p.2 ≤ v.2 at hmin
    change ∀ v∈K, v.2 ≤ r.2 at hmax
    obtain ⟨M,hM,hbound⟩ := compact_majorant χ (isCompact_singleton (x := s))
      (continuousOn_singleton _ _) (b := r.2) (hKs p hp)
    exact ⟨M,hM,fun n v hv j => hbound n s (Set.mem_singleton s) v ⟨hmin v hv,hmax v hv⟩ j⟩
  · exact ⟨fun _ => 0,summable_zero,fun _ p hp _ => (hne ⟨p,hp⟩).elim⟩

theorem continuousOn_termJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (s : ℂ) (j : Fin 6) :
    ContinuousOn (termJet χ n s j) {p : Plane | 0 < p.2} := by
  change ContinuousOn (fun p => termJet χ n s j p) _
  by_cases hn : n = 0
  · simp only [termJet,hn,ite_true]
    exact continuousOn_const
  · simp only [termJet,ite_eq_right hn]
    exact continuousOn_const.mul (continuousOn_modeJet hn (s-1/2) j)

/-- Multiplication by the spectral amplitude preserves the genuine spatial gradient identities. -/
theorem hasFDerivAt_termJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (s : ℂ) (j jx jy : Fin 6)
    (hd : n ≠ 0 → ∀ p : Plane, 0 < p.2 →
      HasFDerivAt (modeJet n (s-1/2) j) (gradient (modeJet n (s-1/2) jx p)
        (modeJet n (s-1/2) jy p)) p)
    (p : Plane) (hp : 0 < p.2) :
    HasFDerivAt (termJet χ n s j) (gradient (termJet χ n s jx p) (termJet χ n s jy p)) p := by
  by_cases hn : n = 0
  · convert! (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) p) using 1
    · funext v
      simp [termJet,hn]
    · apply ContinuousLinearMap.ext
      intro v
      simp [gradient_apply,termJet,hn]
  · have h := (hd hn p hp).const_mul (amplitude χ n s)
    convert! h using 1
    · funext v
      simp [termJet,hn]
    · apply ContinuousLinearMap.ext
      intro v
      simp only [gradient_apply,termJet,ite_eq_right hn,smul_apply,smul_eq_mul]
      ring

/-- The separated differential equation is inherited by each literal coefficient jet. -/
theorem termJet_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (s : ℂ) (p : Plane) (hp : 0 < p.2) :
    -(p.2 : ℂ)^2*(termJet χ n s 3 p+termJet χ n s 5 p) = s*(1-s)*termJet χ n s 0 p := by
  by_cases hn : n = 0
  · simp [termJet,hn]
  · simp only [termJet,ite_eq_right hn]
    have h := mode_eigenvalue hn (s-1/2) p hp
    linear_combination (amplitude χ n s)*h

end DirichletWeylBound.EisensteinFourierJetBounds
