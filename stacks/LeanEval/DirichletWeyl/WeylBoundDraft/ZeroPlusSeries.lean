module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroFrequencyDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroPlusSeries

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
  scales n i/(c*(T+argumentScale n c))

theorem decayScale_pos (n : DyadicSeries.Scale) {T c : ℝ} (hT : 1 ≤ T) (hc : 0 < c)
    (i : Fin 3) : 0 < decayScale n T c i := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  exact div_pos (scales_pos n i) (by positivity)

def arithmeticTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (m : Frequency) : ℂ := CompleteCharacterSum.completeSum χ (m.1 : ZMod (q*r)) m.2.1 m.2.2

def completeZero {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (a b c : ℝ) (m : Frequency) : ℝ :=
  if m.1*m.2.1*m.2.2=0 then ‖arithmeticTerm (r := r) χ m‖*decayProduct a b c m else 0

theorem exists_completeSum_decay_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ a b c : ℝ,
      0 < a → 0 < b → 0 < c →
      Summable (completeZero (r := r) χ a b c) ∧
      (∑' m, completeZero (r := r) χ a b c m) ≤
        (C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*planeBound q a b c := by
  obtain ⟨C,hC,hG⟩ := ZeroFrequency.exists_completeSum_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ a b c ha hb hc
  apply summable_and_tsum_le (NeZero.ne q) ha hb hc (by positivity)
  · intro m
    unfold completeZero
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (decayProduct_nonneg _ _ _ _)
    · rfl
  · intro m
    unfold completeZero zeroWeight
    split_ifs with hm
    · have hg := hG q r hq χ hχ m.1 m.2.1 m.2.2 hm
      unfold arithmeticTerm
      apply (mul_le_mul_of_nonneg_right hg (decayProduct_nonneg _ _ _ _)).trans_eq
      unfold product signedWeight decayProduct
      ring
    · simp

/-- Literal plus-Poisson frequency term, with its actual complete arithmetic factor. -/
def plusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  arithmeticTerm (r := r) χ m * 𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
    (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (frequencyEquiv m))

def zeroTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) : ℂ :=
  if m.1*m.2.1*m.2.2=0 then plusTerm (r := r) χ T d n m else 0

def bound (q : ℕ) (T c : ℝ) (n : DyadicSeries.Scale) (δ ε : ℝ) : ℝ :=
  ((q:ℝ)^(ε-2)/c)*Real.sqrt (volumeScale n)*(argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
    planeBound q (decayScale n T c 0) (decayScale n T c 1) (decayScale n T c 2)

/-- Full infinite zero-frequency contribution of the genuine normalized plus Poisson series. -/
theorem exists_zero_series_bound (δ ε : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d →
      Summable (fun m => ‖zeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖zeroTerm (r := r) χ T d n m‖) ≤ C*bound q T ((q*r:ℕ):ℝ) n δ ε := by
  obtain ⟨CG,hCG,hG⟩ := exists_completeSum_decay_bound ε hε
  obtain ⟨CF,hCF,hF⟩ := RescaledPlusFourier.exists_normalized_plus_lattice_square_bound hδ hδ'
  refine ⟨CG*CF,by positivity,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hs (i : Fin 3) := decayScale_pos n hT hc i
  obtain ⟨hg,hgb⟩ := hG q r hq χ hχ _ _ _ (hs 0) (hs 1) (hs 2)
  let E : ℝ := CF*Real.sqrt (volumeScale n)*(argumentScale n ((q*r:ℕ):ℝ))^(1-2*δ)*T^(1+2*δ)
  have hE : 0 ≤ E := by
    have hT0 : 0 < T := by linarith
    have hX0 : 0 < argumentScale n ((q*r:ℕ):ℝ) := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
    unfold E
    positivity
  have hmajor (m : Frequency) : ‖zeroTerm (r := r) χ T d n m‖ ≤
      E*completeZero (r := r) χ (decayScale n T ((q*r:ℕ):ℝ) 0)
        (decayScale n T ((q*r:ℕ):ℝ) 1) (decayScale n T ((q*r:ℕ):ℝ) 2) m := by
    unfold zeroTerm completeZero
    split_ifs with hm
    · rw [plusTerm,norm_mul]
      have hf := hF q χ T d ((q*r:ℕ):ℝ) n hT hd hc (frequencyEquiv m)
      have he : (∏ i : Fin 3, (1+(scales n i/(((q*r:ℕ):ℝ)*(T+argumentScale n ((q*r:ℕ):ℝ))))*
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
theorem exists_zero_sum_norm_bound (δ ε : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d →
      Summable (zeroTerm (r := r) χ T d n) ∧
      ‖∑' m, zeroTerm (r := r) χ T d n m‖ ≤ C*bound q T ((q*r:ℕ):ℝ) n δ ε := by
  obtain ⟨C,hC,h⟩ := exists_zero_series_bound δ ε hδ hδ' hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd
  obtain ⟨hs,hb⟩ := h q r hq χ hχ T d n hT hd
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans hb⟩

/-- The literal finite-dimensional lattice expression from normalized Poisson. -/
def latticeZeroTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) : ℂ :=
  if m 0*m 1*m 2=0 then
    (CompleteCharacterSum.completeSum χ (m 0 : ZMod (q*r)) (m 1) (m 2))*
      𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
        (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m) else 0

theorem latticeZeroTerm_equiv {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Frequency) :
    latticeZeroTerm (r := r) χ T d n (frequencyEquiv m) = zeroTerm (r := r) χ T d n m := by
  simp [latticeZeroTerm,zeroTerm,plusTerm,arithmeticTerm,frequencyEquiv_apply]

theorem exists_lattice_zero_series_bound (δ ε : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d →
      Summable (fun m => ‖latticeZeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖latticeZeroTerm (r := r) χ T d n m‖) ≤ C*bound q T ((q*r:ℕ):ℝ) n δ ε := by
  obtain ⟨C,hC,h⟩ := exists_zero_series_bound δ ε hδ hδ' hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd
  obtain ⟨hs,hb⟩ := h q r hq χ hχ T d n hT hd
  constructor
  · apply frequencyEquiv.summable_iff.mp
    change Summable (fun m : Frequency => ‖latticeZeroTerm (r := r) χ T d n (frequencyEquiv m)‖)
    simpa only [latticeZeroTerm_equiv] using hs
  · rw [← frequencyEquiv.tsum_eq]
    simpa only [latticeZeroTerm_equiv] using hb

end DirichletWeylBound.ZeroPlusSeries
