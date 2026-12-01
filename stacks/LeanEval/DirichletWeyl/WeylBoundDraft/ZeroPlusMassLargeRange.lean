module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroLatticeDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualZeroModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderArithmetic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Complex
open scoped FourierTransform
namespace DirichletWeylBound.ZeroPlusMassLargeRange
open DyadicPoisson NormalizedMinusEstimate OffstationaryLattice

lemma frequency_eq_lattice (c : ℝ) (m : Fin 3 → ℤ) :
    TriplePhaseFourier.frequency c (fun i => (m i:ℝ))=MultidimensionalPoisson.latticePoint 3 c⁻¹ m := by
  ext i
  change (m i:ℝ)/c=c⁻¹*(m i:ℝ)
  ring

/-- Arbitrary conductor saving together with a fixed summable majorant for every actual zero pattern. -/
theorem exists_weighted_bound {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],∀χ : DirichletCharacter ℂ q,
      ∀T d c : ℝ,1≤T → T≤q → 0<d → 1≤c → c≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) → T^2*(q:ℝ)^κ≤argumentScale n c →
      ∀m : Fin 3 → ℤ,(∃i,m i=0) →
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖≤
        K*(q:ℝ)^(-B)*weight m := by
  obtain ⟨D,hD,hDb⟩ := ZeroPlusLargeRange.exists_uniform_bound (L := L) (B := 2*B+(54*L+14)) hκ
  obtain ⟨E,hE,hEb⟩ := ZeroLatticeDecay.exists_squared_weight hL
  refine ⟨D+E+1,by positivity,?_⟩
  intro q _ χ T d c hT hTq hd hc hcq n hscale hX m hm
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hzero : ∃i,(m i:ℝ)=0 := by obtain ⟨i,hi⟩ := hm;exact ⟨i,by simp [hi]⟩
  have hs := hDb q χ T d c hT hTq hd (by positivity) n hscale hX (fun i => (m i:ℝ)) hzero
  rw [frequency_eq_lattice] at hs
  exact ZeroLatticeDecay.interpolate hq0 hD.le hE.le (norm_nonneg _) (weight_pos m).le hs
    (hEb q χ T d c hT hTq hd hc hcq n hscale m)

lemma zero_coordinates {m : ZeroFrequencyDecay.Frequency} (hm : m.1*m.2.1*m.2.2=0) :
    ∃i,ZeroPlusSeries.frequencyEquiv m i=0 := by
  rcases mul_eq_zero.mp hm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- The exact completeSum/c coefficient costs at most one; the original mass
is preserved, and no finite-field cancellation premise is required. -/
theorem exists_mass_bound {L κ B : ℝ} (hL : 0≤L) (hκ : 0<κ) :
    ∃K : ℝ,0<K ∧ ∀(q r : ℕ) [NeZero q] [NeZero r],
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d : ℝ,
      1≤T → T≤q → 0<d → ((q*r:ℕ):ℝ)≤(q:ℝ)^L → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) → T^2*(q:ℝ)^κ≤argumentScale n ((q*r:ℕ):ℝ) →
      ActualZeroModulus.mass χ T d n false r≤K*(q:ℝ)^(-B) := by
  obtain ⟨K,hK,hb⟩ := exists_weighted_bound (B := B) hL hκ
  let W : ℝ := ∑'m : Fin 3 → ℤ,weight m
  have hW : 0≤W := tsum_nonneg (fun m => (weight_pos m).le)
  refine ⟨K*(W+1),by positivity,?_⟩
  intro q r _ _ χ hχ T d hT hTq hd hcq n hscale hX
  have hc : (1:ℝ)≤((q*r:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos r)
  have hc0 : (0:ℝ)<((q*r:ℕ):ℝ) := by positivity
  let f : ZeroFrequencyDecay.Frequency → ℝ := fun m =>
    ‖ZeroPlusSeries.zeroTerm (r := r) χ T d n m‖/((q*r:ℕ):ℝ)
  have hp (m : ZeroFrequencyDecay.Frequency) : f m≤K*(q:ℝ)^(-B)*weight (ZeroPlusSeries.frequencyEquiv m) := by
    by_cases hm : m.1*m.2.1*m.2.2=0
    · have hf := hb q χ T d ((q*r:ℕ):ℝ) hT hTq hd hc hcq n hscale hX
        (ZeroPlusSeries.frequencyEquiv m) (zero_coordinates hm)
      have hg : ‖ZeroPlusSeries.arithmeticTerm (r := r) χ m‖/((q*r:ℕ):ℝ)≤1 := by
        have he : StationaryRemainderArithmetic.factor (r := r) χ (ZeroPlusSeries.frequencyEquiv m)=
            ZeroPlusSeries.arithmeticTerm (r := r) χ m/((q*r:ℕ):ℂ) := rfl
        have hfac := StationaryRemainderArithmetic.norm_factor_le_one (r := r) χ hχ (ZeroPlusSeries.frequencyEquiv m)
        rw [he,norm_div,Complex.norm_natCast] at hfac
        exact hfac
      dsimp [f]
      rw [ZeroPlusSeries.zeroTerm,ite_eq_left hm,ZeroPlusSeries.plusTerm,norm_mul]
      calc
        _ = (‖ZeroPlusSeries.arithmeticTerm (r := r) χ m‖/((q*r:ℕ):ℝ))*
            ‖𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
              (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖ := by ring
        _ ≤ 1*‖𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) n)
              (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hf
    · simp only [f,ZeroPlusSeries.zeroTerm,ite_eq_right hm,norm_zero,zero_div]
      have hw := weight_pos (ZeroPlusSeries.frequencyEquiv m)
      positivity
  have hw : Summable (fun m : ZeroFrequencyDecay.Frequency => weight (ZeroPlusSeries.frequencyEquiv m)) :=
    summable_weight.comp_injective ZeroPlusSeries.frequencyEquiv.injective
  have hmajor := hw.mul_left (K*(q:ℝ)^(-B))
  have hsum := hmajor.of_nonneg_of_le (fun m => div_nonneg (norm_nonneg _) hc0.le) hp
  have heq : ActualZeroModulus.mass χ T d n false r=∑'m,f m := by
    unfold ActualZeroModulus.mass
    simp only [dite_eq_right (NeZero.ne r),Bool.false_eq_true,ite_false]
    exact tsum_div_const.symm
  rw [heq]
  calc
    _ ≤ ∑'m,K*(q:ℝ)^(-B)*weight (ZeroPlusSeries.frequencyEquiv m) := hsum.tsum_le_tsum hp hmajor
    _ = K*(q:ℝ)^(-B)*W := by rw [hw.tsum_mul_left,ZeroPlusSeries.frequencyEquiv.tsum_eq]
    _ ≤ K*(q:ℝ)^(-B)*(W+1) := by gcongr;linarith
    _ = _ := by ring

end DirichletWeylBound.ZeroPlusMassLargeRange
