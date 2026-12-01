module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroFrequencyDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroMinusSeries

open Complex MeasureTheory ZeroFrequencyDecay GcdDecaySum
open CoupledPoissonWeight DyadicPoisson NormalizedMinusEstimate MultidimensionalPoisson
open scoped FourierTransform

/-- The product indexing and the actual three-dimensional Poisson lattice coincide. -/
def frequencyEquiv : Frequency ≃ (Fin 3 → ℤ) where
  toFun m := ![m.1,m.2.1,m.2.2]
  invFun m := (m 0,m 1,m 2)
  left_inv _ := rfl
  right_inv m := by ext i; fin_cases i <;> rfl

theorem frequencyEquiv_apply (m : Frequency) : frequencyEquiv m = ![m.1,m.2.1,m.2.2] := rfl

def decayScale (n : DyadicSeries.Scale) (T c : ℝ) (i : Fin 3) : ℝ :=
  scales n i/(c*(1+argumentScale n c*T))

theorem decayScale_pos (n : DyadicSeries.Scale) {T c : ℝ} (hT : 1 ≤ T) (hc : 0 < c)
    (hX : 1 ≤ argumentScale n c) (i : Fin 3) : 0 < decayScale n T c i := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < argumentScale n c := by linarith
  exact div_pos (scales_pos n i) (by positivity)

/-- Literal minus-Poisson frequency term, including the signed arithmetic factor. -/
def minusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  arithmeticTerm (r := r) χ m * 𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
    (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (frequencyEquiv m))

def zeroTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  if m.1*m.2.1*m.2.2=0 then minusTerm (r := r) χ T d n m else 0

def bound (q : ℕ) (T c : ℝ) (n : DyadicSeries.Scale) (A ε : ℝ) : ℝ :=
  ((q:ℝ)^(ε-2)/c)*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n c/T)^(-A)*
    planeBound q (decayScale n T c 0) (decayScale n T c 1) (decayScale n T c 2)

/-- Full infinite zero-frequency contribution of the genuine normalized minus Poisson series. -/
theorem exists_zero_series_bound (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d → 1 ≤ argumentScale n ((q*r:ℕ):ℝ) →
      Summable (fun m => ‖zeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖zeroTerm (r := r) χ T d n m‖) ≤ C*bound q T ((q*r:ℕ):ℝ) n A ε := by
  obtain ⟨CG,hCG,hG⟩ := exists_completeSum_decay_bound ε hε
  obtain ⟨CF,hCF,hF⟩ := RescaledMinusFourier.exists_normalized_minus_lattice_square_bound A hA
  refine ⟨CG*CF,by positivity,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd hX
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hs (i : Fin 3) := decayScale_pos n hT hc hX i
  obtain ⟨hg,hgb⟩ := hG q r hq χ hχ _ _ _ (hs 0) (hs 1) (hs 2)
  let E : ℝ := CF*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n ((q*r:ℕ):ℝ)/T)^(-A)
  have hE : 0 ≤ E := by
    have hT0 : 0 < T := by linarith
    unfold E
    positivity
  have hmajor (m : Frequency) : ‖zeroTerm (r := r) χ T d n m‖ ≤
      E*completeZero (r := r) χ (decayScale n T ((q*r:ℕ):ℝ) 0)
        (decayScale n T ((q*r:ℕ):ℝ) 1) (decayScale n T ((q*r:ℕ):ℝ) 2) m := by
    unfold zeroTerm completeZero
    split_ifs with hm
    · rw [minusTerm,norm_mul]
      have hf := hF q χ T d ((q*r:ℕ):ℝ) n hT hd hc hX (frequencyEquiv m)
      have he : (∏ i : Fin 3, (1+(scales n i/(((q*r:ℕ):ℝ)*(1+argumentScale n ((q*r:ℕ):ℝ)*T)))*
          |((frequencyEquiv m) i : ℝ)|)⁻¹^2) =
          decayProduct (decayScale n T ((q*r:ℕ):ℝ) 0) (decayScale n T ((q*r:ℕ):ℝ) 1)
            (decayScale n T ((q*r:ℕ):ℝ) 2) m := by
        rw [Fin.prod_univ_three]
        simp [frequencyEquiv_apply,decayProduct,decayScale,decay,mul_assoc]
      rw [he] at hf
      exact (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans_eq (by ring)
    · simp
  have hmajorSum := hg.mul_left E
  have hsum := Summable.of_nonneg_of_le (fun m => norm_nonneg _) hmajor hmajorSum
  refine ⟨hsum, (Summable.tsum_le_tsum hmajor hsum hmajorSum).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hgb hE).trans_eq (by unfold E bound; ring)

/-- Absolute convergence also bounds the actual complex zero-mode contribution. -/
theorem exists_zero_sum_norm_bound (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d → 1 ≤ argumentScale n ((q*r:ℕ):ℝ) →
      Summable (zeroTerm (r := r) χ T d n) ∧
      ‖∑' m, zeroTerm (r := r) χ T d n m‖ ≤ C*bound q T ((q*r:ℕ):ℝ) n A ε := by
  obtain ⟨C,hC,h⟩ := exists_zero_series_bound A ε hA hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd hX
  obtain ⟨hs,hb⟩ := h q r hq χ hχ T d n hT hd hX
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans hb⟩

/-- The literal finite-dimensional lattice expression from normalized Poisson. -/
def latticeZeroTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) : ℂ :=
  if m 0*m 1*m 2=0 then
    (χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0 : ZMod (q*r))) (m 1) (m 2))*
      𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
        (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m) else 0

theorem latticeZeroTerm_equiv {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) :
    latticeZeroTerm (r := r) χ T d n (frequencyEquiv m) = zeroTerm (r := r) χ T d n m := by
  simp [latticeZeroTerm,zeroTerm,minusTerm,arithmeticTerm,frequencyEquiv_apply]

theorem exists_lattice_zero_series_bound (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d → 1 ≤ argumentScale n ((q*r:ℕ):ℝ) →
      Summable (fun m => ‖latticeZeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖latticeZeroTerm (r := r) χ T d n m‖) ≤ C*bound q T ((q*r:ℕ):ℝ) n A ε := by
  obtain ⟨C,hC,h⟩ := exists_zero_series_bound A ε hA hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd hX
  obtain ⟨hs,hb⟩ := h q r hq χ hχ T d n hT hd hX
  constructor
  · apply frequencyEquiv.summable_iff.mp
    change Summable (fun m : Frequency => ‖latticeZeroTerm (r := r) χ T d n (frequencyEquiv m)‖)
    simpa only [latticeZeroTerm_equiv] using hs
  · rw [← frequencyEquiv.tsum_eq]
    simpa only [latticeZeroTerm_equiv] using hb

end DirichletWeylBound.ZeroMinusSeries
