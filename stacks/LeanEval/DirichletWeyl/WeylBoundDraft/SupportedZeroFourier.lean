module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroPlusSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroMinusSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledSmallMinusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SupportedZeroFourier
open Complex Real MeasureTheory ZeroFrequencyDecay GcdDecaySum
open MultidimensionalPoisson DyadicPoisson NormalizedMinusEstimate
open scoped FourierTransform

/-- The supported low-X coefficient; first-frequency zero contributions occur only at r=1. -/
def lowBound (q r : ℕ) (T c : ℝ) (n : DyadicSeries.Scale) (δ ε : ℝ) : ℝ :=
  ((q:ℝ)^(ε-2)/c)*Real.sqrt (volumeScale n)*(argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
    SupportedZeroFrequencyDecay.bound q r (ZeroPlusSeries.decayScale n T c 0)
      (ZeroPlusSeries.decayScale n T c 1) (ZeroPlusSeries.decayScale n T c 2)

/-- Every true plus Fourier zero mode, with coprimality retained before summation. -/
theorem exists_plus_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d →
      Summable (fun m => ‖ZeroPlusSeries.zeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖ZeroPlusSeries.zeroTerm (r := r) χ T d n m‖) ≤ C*lowBound q r T ((q*r:ℕ):ℝ) n δ ε := by
  obtain ⟨CG,hCG,hG⟩ := SupportedZeroSeries.exists_weighted_bound ε hε
  obtain ⟨CF,hCF,hF⟩ := RescaledPlusFourier.exists_normalized_plus_lattice_square_bound hδ hδ'
  refine ⟨CG*CF,by positivity,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hs (i : Fin 3) := ZeroPlusSeries.decayScale_pos n hT hc i
  let E : ℝ := CF*Real.sqrt (volumeScale n)*(argumentScale n ((q*r:ℕ):ℝ))^(1-2*δ)*T^(1+2*δ)
  have hE : 0 ≤ E := by
    have hT0 : 0 < T := zero_lt_one.trans_le hT
    have hX0 : 0 < argumentScale n ((q*r:ℕ):ℝ) := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
    dsimp [E]
    positivity
  have hb := hG q r hq χ hχ false _ _ _ E (hs 0) (hs 1) (hs 2) hE
    (fun m => 𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m)))
  have hpoint (m : Frequency) := hF q χ T d ((q*r:ℕ):ℝ) n hT hd hc (ZeroPlusSeries.frequencyEquiv m)
  have hf (m : Frequency) : ‖𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖ ≤
      E*decayProduct (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
        (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1) (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) m := by
    have he : (∏ i : Fin 3, (1+(scales n i/(((q*r:ℕ):ℝ)*(T+argumentScale n ((q*r:ℕ):ℝ))))*
        |((ZeroPlusSeries.frequencyEquiv m) i : ℝ)|)⁻¹^2) =
        decayProduct (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1) (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) m := by
      rw [Fin.prod_univ_three]
      simp [ZeroPlusSeries.frequencyEquiv_apply,decayProduct,ZeroPlusSeries.decayScale,decay,mul_assoc]
    simpa only [he] using hpoint m
  obtain ⟨hsum,hb⟩ := hb hf
  refine ⟨hsum,?_⟩
  apply hb.trans_eq
  unfold E lowBound
  ring

/-- Small-X minus Fourier modes retain the same supported low coefficient. -/
theorem exists_small_minus_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d → argumentScale n ((q*r:ℕ):ℝ) < 1 →
      Summable (fun m => ‖ZeroMinusSeries.zeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖ZeroMinusSeries.zeroTerm (r := r) χ T d n m‖) ≤ C*lowBound q r T ((q*r:ℕ):ℝ) n δ ε := by
  obtain ⟨CG,hCG,hG⟩ := SupportedZeroSeries.exists_weighted_bound ε hε
  obtain ⟨CF,hCF,hF⟩ := RescaledSmallMinusFourier.exists_normalized_minus_lattice_square_bound hδ hδ'
  refine ⟨CG*CF,by positivity,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd hXlt
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hs (i : Fin 3) := ZeroPlusSeries.decayScale_pos n hT hc i
  let E : ℝ := CF*Real.sqrt (volumeScale n)*(argumentScale n ((q*r:ℕ):ℝ))^(1-2*δ)*T^(1+2*δ)
  have hE : 0 ≤ E := by
    have hT0 : 0 < T := zero_lt_one.trans_le hT
    have hX0 : 0 < argumentScale n ((q*r:ℕ):ℝ) := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
    dsimp [E]
    positivity
  have hb := hG q r hq χ hχ true _ _ _ E (hs 0) (hs 1) (hs 2) hE
    (fun m => 𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m)))
  have hpoint (m : Frequency) := hF q χ T d ((q*r:ℕ):ℝ) n hT hd hc hXlt (ZeroPlusSeries.frequencyEquiv m)
  have hf (m : Frequency) : ‖𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖ ≤
      E*decayProduct (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
        (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1) (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) m := by
    have he : (∏ i : Fin 3, (1+(scales n i/(((q*r:ℕ):ℝ)*(T+argumentScale n ((q*r:ℕ):ℝ))))*
        |((ZeroPlusSeries.frequencyEquiv m) i : ℝ)|)⁻¹^2) =
        decayProduct (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1) (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) m := by
      rw [Fin.prod_univ_three]
      simp [ZeroPlusSeries.frequencyEquiv_apply,decayProduct,ZeroPlusSeries.decayScale,decay,mul_assoc]
    simpa only [he] using hpoint m
  obtain ⟨hsum,hb⟩ := hb hf
  refine ⟨hsum,?_⟩
  apply hb.trans_eq
  unfold E lowBound
  ring

/-- The genuine large-X minus decay, retaining exact arithmetic support. -/
def largeBound (q r : ℕ) (T c : ℝ) (n : DyadicSeries.Scale) (A ε : ℝ) : ℝ :=
  ((q:ℝ)^(ε-2)/c)*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n c/T)^(-A)*
    SupportedZeroFrequencyDecay.bound q r (ZeroMinusSeries.decayScale n T c 0)
      (ZeroMinusSeries.decayScale n T c 1) (ZeroMinusSeries.decayScale n T c 2)

theorem exists_large_minus_bound {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (T d : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 0 < d → 1 ≤ argumentScale n ((q*r:ℕ):ℝ) →
      Summable (fun m => ‖ZeroMinusSeries.zeroTerm (r := r) χ T d n m‖) ∧
      (∑' m, ‖ZeroMinusSeries.zeroTerm (r := r) χ T d n m‖) ≤ C*largeBound q r T ((q*r:ℕ):ℝ) n A ε := by
  obtain ⟨CG,hCG,hG⟩ := SupportedZeroSeries.exists_weighted_bound ε hε
  obtain ⟨CF,hCF,hF⟩ := RescaledMinusFourier.exists_normalized_minus_lattice_square_bound A hA
  refine ⟨CG*CF,by positivity,?_⟩
  intro q r _ _ hq χ hχ T d n hT hd hX
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hs (i : Fin 3) := ZeroMinusSeries.decayScale_pos n hT hc hX i
  let E : ℝ := CF*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n ((q*r:ℕ):ℝ)/T)^(-A)
  have hE : 0 ≤ E := by
    have hT0 : 0 < T := zero_lt_one.trans_le hT
    have hX0 : 0 < argumentScale n ((q*r:ℕ):ℝ) := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
    dsimp [E]
    positivity
  have hb := hG q r hq χ hχ true _ _ _ E (hs 0) (hs 1) (hs 2) hE
    (fun m => 𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroMinusSeries.frequencyEquiv m)))
  have hpoint (m : Frequency) := hF q χ T d ((q*r:ℕ):ℝ) n hT hd hc hX (ZeroMinusSeries.frequencyEquiv m)
  have hf (m : Frequency) : ‖𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroMinusSeries.frequencyEquiv m))‖ ≤
      E*decayProduct (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
        (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 1) (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) m := by
    have he : (∏ i : Fin 3, (1+(scales n i/(((q*r:ℕ):ℝ)*(1+argumentScale n ((q*r:ℕ):ℝ)*T)))*
        |((ZeroMinusSeries.frequencyEquiv m) i : ℝ)|)⁻¹^2) =
        decayProduct (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
          (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 1) (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) m := by
      rw [Fin.prod_univ_three]
      simp [ZeroMinusSeries.frequencyEquiv_apply,decayProduct,ZeroMinusSeries.decayScale,decay,mul_assoc]
    simpa only [he] using hpoint m
  obtain ⟨hsum,hb⟩ := hb hf
  refine ⟨hsum,?_⟩
  apply hb.trans_eq
  unfold E largeBound
  ring

end DirichletWeylBound.SupportedZeroFourier
