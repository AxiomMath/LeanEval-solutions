module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HWeightedPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedHSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HOctantPoisson

open Complex MeasureTheory MultidimensionalPoisson KloostermanPoisson CompleteCharacterSumH
open scoped FourierTransform

abbrev Frequency := Fin 3 → ℤ
abbrev Signs := Fin 3 → Bool
abbrev PositiveFrequency := Fin 3 → ℕ+

def signed (b : Bool) (n : ℕ+) : ℤ := if b then -(n.val : ℤ) else n.val

theorem signed_ne_zero (b : Bool) (n : ℕ+) : signed b n ≠ 0 := by
  cases b <;> simp [signed,n.ne_zero]

theorem natAbs_signed (b : Bool) (n : ℕ+) : (signed b n).natAbs = n.val := by
  cases b <;> simp [signed]

def octant (e : Signs) (n : PositiveFrequency) : Frequency := fun i => signed (e i) (n i)

def nonzeroEquiv : (Signs × PositiveFrequency) ≃ {m : Frequency // ∀ i, m i ≠ 0} where
  toFun p := ⟨octant p.1 p.2,fun i => signed_ne_zero _ _⟩
  invFun m := (fun i => decide (m.val i < 0),fun i => ⟨(m.val i).natAbs,Int.natAbs_pos.mpr (m.property i)⟩)
  left_inv p := by
    apply Prod.ext
    · funext i
      have hn : (0:ℤ) < (p.2 i).val := by exact_mod_cast (p.2 i).property
      cases h : p.1 i <;> simp [octant,signed,h,not_lt.mpr (le_of_lt hn)]
    · funext i
      apply Subtype.ext
      exact natAbs_signed _ _
  right_inv m := by
    apply Subtype.ext
    funext i
    change (if decide (m.val i < 0) then -((m.val i).natAbs : ℤ) else ((m.val i).natAbs : ℤ)) = m.val i
    rw [Int.natCast_natAbs]
    by_cases h : m.val i < 0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem nonzeroEquiv_apply (e : Signs) (n : PositiveFrequency) :
    (nonzeroEquiv (e,n)).val = octant e n := rfl

/-- Every nonzero signed triple occurs exactly once among the eight positive octants. -/
theorem tsum_nonzero {f : Frequency → ℂ} (hf : Summable f) :
    (∑' m : {m : Frequency // ∀ i, m i ≠ 0}, f m.val) =
      ∑ e : Signs, ∑' n : PositiveFrequency, f (octant e n) := by
  have hs : Summable (fun p : Signs × PositiveFrequency => f (octant p.1 p.2)) :=
    nonzeroEquiv.summable_iff.mpr (hf.subtype _)
  rw [← nonzeroEquiv.tsum_eq (fun m => f m.val)]
  change (∑' p : Signs × PositiveFrequency, f (octant p.1 p.2)) = _
  rw [hs.tsum_prod' hs.prod_factor,tsum_fintype]

/-- Zero patterns, including overlaps and the origin, are retained exactly once. -/
def zeroPart (f : Frequency → ℂ) (m : Frequency) : ℂ :=
  if ∀ i, m i ≠ 0 then 0 else f m

theorem summable_zeroPart {f : Frequency → ℂ} (hf : Summable f) : Summable (zeroPart f) := by
  classical
  have : zeroPart f = Set.indicator {m | ¬∀ i, m i ≠ 0} f := by
    funext m
    simp only [zeroPart,Set.indicator_apply,Set.mem_ofPred_eq,ite_not]
  rw [this]
  exact hf.indicator _

/-- Absolute convergence justifies the actual zero/eight-octant partition. -/
theorem tsum_eq_zero_add_octants {f : Frequency → ℂ} (hf : Summable f) :
    (∑' m, f m) = (∑' m, zeroPart f m) + ∑ e : Signs, ∑' n : PositiveFrequency, f (octant e n) := by
  classical
  rw [← tsum_nonzero hf]
  have ht : (∑' m : {m : Frequency // ∀ i, m i ≠ 0}, f m.val) =
      ∑' m : Frequency, ({m : Frequency | ∀ i, m i ≠ 0} : Set Frequency).indicator f m :=
    tsum_subtype {m : Frequency | ∀ i, m i ≠ 0} f
  rw [ht]
  have h0 := summable_zeroPart hf
  have h1 := hf.indicator {m | ∀ i, m i ≠ 0}
  rw [← h0.tsum_add h1]
  apply tsum_congr
  intro m
  simp only [zeroPart,Set.indicator_apply,Set.mem_ofPred_eq]
  split_ifs <;> simp

/-- The residue-ring unit for an ordinary integer sign. -/
def signUnit (q : ℕ) (b : Bool) : (ZMod q)ˣ := if b then -1 else 1

theorem signed_cast (q : ℕ) (b : Bool) (n : ℕ+) :
    (signed b n : ZMod q) = (n.val : ZMod q)*(signUnit q b : ZMod q) := by
  cases b <;> simp [signed,signUnit]

def signProduct (q : ℕ) (e : Signs) : (ZMod q)ˣ := signUnit q (e 0)*signUnit q (e 1)*signUnit q (e 2)

/-- Exact signed H coefficient ready for the genuine four-variable Dirichlet series. -/
theorem H_octant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : Signs) (n : PositiveFrequency) (r : ℕ) :
    H χ ((octant e n) 0) ((octant e n) 1) ((octant e n) 2) r =
      H χ (n 0).val (n 1).val ((n 2).val*(signProduct q e : ZMod q)) r := by
  simp only [octant,signed_cast,signProduct]
  exact SignedHSeries.H_units χ _ _ _ r _ _ _

theorem octant_injective (e : Signs) : Function.Injective (octant e) := by
  intro n m h
  have he : nonzeroEquiv (e,n) = nonzeroEquiv (e,m) := Subtype.ext h
  exact congrArg Prod.snd (nonzeroEquiv.injective he)

theorem H_minus_octant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : Signs) (n : PositiveFrequency) (r : ℕ) :
    H χ (-((octant e n) 0 : ZMod q)) ((octant e n) 1) ((octant e n) 2) r =
      H χ (n 0).val (n 1).val ((n 2).val*(↑(-(signProduct q e)) : ZMod q)) r := by
  simp only [octant,signed_cast,signProduct]
  have h := SignedHSeries.H_units χ ((n 0).val : ZMod q) ((n 1).val : ZMod q) ((n 2).val : ZMod q)
    r (-signUnit q (e 0)) (signUnit q (e 1)) (signUnit q (e 2))
  simpa only [Units.val_neg,mul_neg,neg_mul] using h

def plusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) : ℂ :=
  (if (n 0).val.Coprime r then H χ (n 0).val (n 1).val ((n 2).val*(signProduct q e : ZMod q)) r else 0)*
    ZMod.stdAddChar (((octant e n) 0*(octant e n) 1*(octant e n) 2 : ℤ) : ZMod (q*r))*
    𝓕 (NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) k)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (octant e n))

def minusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) : ℂ :=
  (if (n 0).val.Coprime r then H χ (n 0).val (n 1).val ((n 2).val*(↑(-(signProduct q e)) : ZMod q)) r else 0)*
    ZMod.stdAddChar ((-((octant e n) 0)*(octant e n) 1*(octant e n) 2 : ℤ) : ZMod (q*r))*
    𝓕 (NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) k)
      (latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (octant e n))

theorem plusH_octant {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) :
    HWeightedPoisson.plusH (r := r) χ T d k (octant e n) = plusTerm (r := r) χ T d k e n := by
  simp only [HWeightedPoisson.plusH,plusTerm,H_octant]
  rw [show ((octant e n) 0).natAbs = (n 0).val from natAbs_signed _ _]

theorem minusH_octant {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (k : DyadicSeries.Scale) (e : Signs) (n : PositiveFrequency) :
    HWeightedPoisson.minusH (r := r) χ T d k (octant e n) = minusTerm (r := r) χ T d k e n := by
  simp only [HWeightedPoisson.minusH,minusTerm,H_minus_octant]
  rw [show ((octant e n) 0).natAbs = (n 0).val from natAbs_signed _ _]

theorem summable_norm_plusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs) :
    Summable (fun n => ‖plusTerm (r := r) χ T d k e n‖) := by
  simpa only [Function.comp_def,plusH_octant] using
    (HWeightedPoisson.summable_norm_plusH (r := r) χ hχ hT hd k).comp_injective (octant_injective e)

theorem summable_norm_minusTerm {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs) :
    Summable (fun n => ‖minusTerm (r := r) χ T d k e n‖) := by
  simpa only [Function.comp_def,minusH_octant] using
    (HWeightedPoisson.summable_norm_minusH (r := r) χ hχ hT hd k).comp_injective (octant_injective e)

/-- Actual normalized plus Poisson with zero modes and all eight signed positive octants. -/
theorem poisson_plus_octants {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) :
    (((q*r:ℕ):ℂ)*(q:ℂ)) *
      (∑' m : Frequency, weightPlus (r := r) χ (frequencyVector m)*
        NormalizedDyadicWeight.plus χ T d ((q*r:ℕ):ℝ) k (latticePoint 3 1 m)) =
      χ (-1)*((∑' m, zeroPart (HWeightedPoisson.plusH (r := r) χ T d k) m) +
        ∑ e : Signs, ∑' n, plusTerm (r := r) χ T d k e n) := by
  rw [HWeightedPoisson.poisson_plus_H χ hχ hT hd k]
  rw [tsum_eq_zero_add_octants (HWeightedPoisson.summable_norm_plusH χ hχ hT hd k).of_norm]
  simp only [plusH_octant]

/-- Actual normalized minus Poisson, with the additional minus in H and in its cubic phase. -/
theorem poisson_minus_octants {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) :
    (((q*r:ℕ):ℂ)*(q:ℂ)) *
      (∑' m : Frequency, weightMinus (r := r) χ (frequencyVector m)*
        NormalizedDyadicWeight.minus χ T d ((q*r:ℕ):ℝ) k (latticePoint 3 1 m)) =
      (∑' m, zeroPart (HWeightedPoisson.minusH (r := r) χ T d k) m) +
        ∑ e : Signs, ∑' n, minusTerm (r := r) χ T d k e n := by
  rw [HWeightedPoisson.poisson_minus_H χ hχ hT hd k]
  rw [tsum_eq_zero_add_octants (HWeightedPoisson.summable_norm_minusH χ hχ hT hd k).of_norm]
  simp only [minusH_octant]

end DirichletWeylBound.HOctantPoisson
