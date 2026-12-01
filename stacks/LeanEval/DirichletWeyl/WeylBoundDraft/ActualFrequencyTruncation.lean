module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusLatticeDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyLatticeTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyCutoffPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Complex
open scoped FourierTransform
namespace DirichletWeylBound.ActualFrequencyTruncation
open DyadicPoisson NormalizedMinusEstimate TriplePhaseStationaryDyadic OffstationaryLattice
open MultidimensionalPoisson FrequencyLatticeTail StationaryRemainderArithmetic

/-- Reflection dictated by the genuine minus Poisson formula. -/
def reflect (m : Fin 3 → ℤ) : Fin 3 → ℤ := ![-m 0,m 1,m 2]

/-- Actual normalized Poisson frequency summand, including the external 1/c. -/
def term {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (minus : Bool) (m : Fin 3 → ℤ) : ℂ :=
  if minus then χ (-1)*factor (r := r) χ (reflect m)*
    𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)
  else factor (r := r) χ m*
    𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)

lemma term_minus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) :
    term (r := r) χ T d n true m =
      ((χ (-1)*CompleteCharacterSum.completeSum χ (-(m 0:ZMod (q*r))) (m 1) (m 2))*
      𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n)
        (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m))/((q*r:ℕ):ℂ) := by
  simp [term,factor,reflect]
  ring

lemma term_plus {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℤ) :
    term (r := r) χ T d n false m =
      (CompleteCharacterSum.completeSum χ (m 0:ZMod (q*r)) (m 1) (m 2)*
      𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
        (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m))/((q*r:ℕ):ℂ) := by
  simp only [term,Bool.false_eq_true,ite_false,factor]
  ring

/-- Both actual signs have one squared summable majorant, without finite-field assumptions. -/
theorem exists_squared_weight {L : ℝ} (hL : 0≤L) : ∃D : ℝ,0<D ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r],∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d : ℝ,
      1≤T → T≤q → 0<d → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) → ∀b : Bool,∀m : Fin 3 → ℤ,
      ‖term (r := r) χ T d n b m‖≤D*(q:ℝ)^(54*L+15)*(weight m)^2 := by
  obtain ⟨Dp,hDp,hp⟩ := ZeroLatticeDecay.exists_squared_weight hL
  obtain ⟨Dm,hDm,hm⟩ := MinusLatticeDecay.exists_squared_weight hL
  refine ⟨Dp+Dm,by positivity,?_⟩
  intro q r _ _ χ hχ T d hT hTq hd hcq n hscale b m
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hc : (1:ℝ)≤((q*r:ℕ):ℝ) := by exact_mod_cast NeZero.pos (q*r)
  cases b
  · simp only [term,Bool.false_eq_true,ite_false,norm_mul]
    calc
      _ ≤ ‖𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (norm_factor_le_one χ hχ m)
      _ ≤ Dp*(q:ℝ)^(54*L+14)*(weight m)^2 := hp q χ T d _ hT hTq hd hc hcq n hscale m
      _ ≤ _ := by
        gcongr
        · linarith only [hDm]
        · norm_num
  · simp only [term,ite_true,norm_mul]
    have ha : ‖χ (-1)‖*‖factor (r := r) χ (reflect m)‖≤1 :=
      (mul_le_mul (χ.norm_le_one _) (norm_factor_le_one χ hχ (reflect m))
        (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    calc
      _ ≤ ‖𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) n) (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) ha
      _ ≤ Dm*(q:ℝ)^(54*L+15)*(weight m)^2 := hm q χ T d _ hT hTq hd hc hcq n hscale m
      _ ≤ _ := by gcongr;linarith only [hDp]

/-- A polynomial cutoff fixed before conductor, character and all physical parameters. -/
theorem exists_truncation {L B : ℝ} (hL : 0≤L) (_hB : 0<B) :
    ∃M : ℕ,∃K : ℝ,0<K ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r],2≤q → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀T d : ℝ,1≤T → T≤q → 0<d → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
    (∀i,scales n i≤(q:ℝ)^L) → ∀b : Bool,
    Summable (fun m => ‖term (r := r) χ T d n b m‖) ∧
    Summable (fun m => ‖tail ((q:ℝ)^(M:ℝ)) (term (r := r) χ T d n b) m‖) ∧
    (∑'m,term (r := r) χ T d n b m)=
      (∑m∈box ((q:ℝ)^(M:ℝ)),term (r := r) χ T d n b m)+
      (∑'m,tail ((q:ℝ)^(M:ℝ)) (term (r := r) χ T d n b) m) ∧
    (∑'m,‖tail ((q:ℝ)^(M:ℝ)) (term (r := r) χ T d n b) m‖)≤K*(q:ℝ)^(-B) := by
  obtain ⟨D,hD,hDb⟩ := exists_squared_weight hL
  obtain ⟨M,hM⟩ := FrequencyCutoffPowers.exists_order (54*L+15) B
  let W := ∑'m,weight m
  have hW : 0≤W := tsum_nonneg (fun m => (weight_pos m).le)
  refine ⟨M,D*(W+1),by positivity,?_⟩
  intro q r _ _ hq χ hχ T d hT hTq hd hcq n hscale b
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by positivity
  have hf := hDb q r χ hχ T d hT hTq hd hcq n hscale b
  have hA : 0≤D*(q:ℝ)^(54*L+15) := by positivity
  have hs := FrequencyLatticeTail.summable_norm hA hf
  refine ⟨hs,summable_norm_tail hs _,decomposition hs.of_norm _,?_⟩
  apply (sum_norm_tail_le hA (by positivity) hf).trans
  have hsave := FrequencyCutoffPowers.saving hq1 hM
  calc
    _ = D*W*((q:ℝ)^(54*L+15)*((q:ℝ)^(M:ℝ))⁻¹^2) := by ring
    _ ≤ D*W*(q:ℝ)^(-B) := by exact mul_le_mul_of_nonneg_left hsave (by positivity)
    _ ≤ _ := by gcongr;linarith

end DirichletWeylBound.ActualFrequencyTruncation
