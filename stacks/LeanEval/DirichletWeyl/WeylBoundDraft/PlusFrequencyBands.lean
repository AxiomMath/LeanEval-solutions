module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LargePhaseBands

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
namespace DirichletWeylBound.PlusFrequencyBands
open HOctantPoisson StationaryRemainderRange

lemma abs_frequencies (e : Signs) (w : Index) (i : Fin 3) :
    |frequencies e w i|=(HActualMellin.frequency w i : ℝ) := by
  simp only [frequencies,octant,signed]
  split_ifs <;> simp

lemma band_frequency {q : ℕ} {M : Fin 3 → ℝ} {C : ℝ} {w : Index}
    (hw : w∈band q M C) (e : Signs) (i : Fin 3) : M i/2≤|frequencies e w i| := by
  classical
  have h := (Finset.mem_filter.mp hw).2 i.castSucc
  simp only [RescaledFourierProfile.physicalScales,Fin.lastCases_castSucc] at h
  rw [abs_frequencies]
  fin_cases i <;> simpa [RescaledFourierProfile.physicalScales,HSeriesMellin.point,HActualMellin.frequency] using h

/-- The actual physical modulus is a positive integer, so it is at least one. -/
lemma one_le_modulus {q : ℕ} [NeZero q] (w : Index) : 1≤modulus q w := by
  rw [modulus_eq]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne q) w.2.2.ne_zero)

/-- Exact factor8 comparison between the dyadic center and every actual signed Fourier point. -/
lemma actual_frequency {q : ℕ} [NeZero q] {T κ : ℝ} (hT : 0≤T) (k : DyadicSeries.Scale)
    {M : Fin 3 → ℝ} {C : ℝ} (hM : ∀ i,0<M i) (hC : 0<C) {w : Index}
    (hw : w∈band q M C) (e : Signs) (i : Fin 3)
    (hi : 8*(T+NormalizedMinusEstimate.argumentScale k C)*(q : ℝ)^κ≤M i*DyadicPoisson.scales k i/C) :
    (T+NormalizedMinusEstimate.argumentScale k (modulus q w))*(q : ℝ)^κ≤
      DyadicPoisson.scales k i*|(TriplePhaseFourier.frequency (modulus q w) (frequencies e w)) i| := by
  have hc := modulus_pos q w
  have hN := DyadicPoisson.scales_pos k i
  have hm := band_frequency hw e i
  have hcu := (band_modulus hM hC hw).2
  have hX := (LargePhaseBands.argument_comparison k hM hC hw).2
  have hpow : 0≤(q : ℝ)^κ := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hlow : M i*DyadicPoisson.scales k i/(4*C)≤DyadicPoisson.scales k i*|frequencies e w i|/modulus q w := by
    calc
      _ = DyadicPoisson.scales k i*(M i/2)/(2*C) := by ring
      _ ≤ DyadicPoisson.scales k i*|frequencies e w i|/modulus q w := by gcongr
  have hcenter : 2*(T+NormalizedMinusEstimate.argumentScale k C)*(q : ℝ)^κ≤M i*DyadicPoisson.scales k i/(4*C) := by
    have hh := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ)<4)).mpr hi
    refine le_of_eq_of_le ?_ (hh.trans_eq ?_)
    · ring
    · ring
  have ht : (T+NormalizedMinusEstimate.argumentScale k (modulus q w))*(q : ℝ)^κ≤
      2*(T+NormalizedMinusEstimate.argumentScale k C)*(q : ℝ)^κ := by
    apply mul_le_mul_of_nonneg_right _ hpow
    linarith
  change _≤DyadicPoisson.scales k i*|frequencies e w i/modulus q w|
  rw [abs_div,abs_of_pos hc,← mul_div_assoc]
  exact ht.trans (hcenter.trans hlow)

/-- High-frequency predicate at the actual natural center scale T+X. -/
def high (q T κ : ℝ) (v : NonoscillatoryDyadicAssembly.Index) : Prop :=
  ∃ i : Fin 3, 8*(T+NormalizedMinusEstimate.argumentScale (NonoscillatoryDyadicAssembly.primal v)
    (NonoscillatoryDyadicAssembly.modulus v))*q^κ≤
      NonoscillatoryDyadicAssembly.dual v i*DyadicPoisson.scales (NonoscillatoryDyadicAssembly.primal v) i/
        NonoscillatoryDyadicAssembly.modulus v

lemma actual_norm {q : ℕ} [NeZero q] {T κ : ℝ} (hT : 0≤T)
    (v : NonoscillatoryDyadicAssembly.Index) (hv : high q T κ v) (e : Signs) {w : Index}
    (hw : w∈band q (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v)) :
    (T+NormalizedMinusEstimate.argumentScale (NonoscillatoryDyadicAssembly.primal v) (modulus q w))*(q : ℝ)^κ≤
      ‖DyadicRescale.scale (NonoscillatoryDyadicAssembly.primal v)
        (TriplePhaseFourier.frequency (modulus q w) (frequencies e w))‖ := by
  obtain ⟨i,hi⟩ := hv
  apply (actual_frequency hT _ (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _) hw e i hi).trans
  have hh := PiLp.norm_apply_le (DyadicRescale.scale (NonoscillatoryDyadicAssembly.primal v)
    (TriplePhaseFourier.frequency (modulus q w) (frequencies e w))) i
  simpa [DyadicRescale.scale_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (DyadicPoisson.scales_pos _ _)] using hh

end DirichletWeylBound.PlusFrequencyBands
