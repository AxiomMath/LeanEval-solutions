module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalFrequencyBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPoissonTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyPoissonConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPoissonBridge
open Complex Real HOctantPoisson PhysicalDyadicIndices PhysicalPoissonTerms

/-- The existing finite modulus band with its actual smooth window. -/
def weighted (q : ℕ) (p : Base) (f : ℕ+ → ℂ) : ℂ :=
  ∑r∈ZeroDyadicAssembly.moduli q ((2:ℝ)^p.2),PhysicalModulusWindow.extend
    (fun r => (DyadicPartition.window (((q*r.val:ℕ):ℝ)/(2:ℝ)^p.2):ℂ)*f r) r

lemma weighted_add (q : ℕ) (p : Base) (f g : ℕ+ → ℂ) :
    weighted q p (fun r => f r+g r)=weighted q p f+weighted q p g := by
  unfold weighted
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend
  split_ifs <;> ring

lemma weighted_sum {ι : Type*} [Fintype ι] (q : ℕ) (p : Base) (f : ι → ℕ+ → ℂ) :
    (∑i,weighted q p (f i))=weighted q p (fun r => ∑i,f i r) := by
  unfold weighted
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend
  split_ifs <;> simp [Finset.mul_sum]

lemma plus_block {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (p : Base) (k : Fin 3 → ℕ) :
    (∑e : Signs,∑w∈StationaryRemainderRange.band q
      (NonoscillatoryDyadicAssembly.dual (encode p k)) (NonoscillatoryDyadicAssembly.modulus (encode p k)),
      ActualPlusPhysicalSum.originalTerm χ T d (encode p k) e w)=
      weighted q p (fun r => ∑'m,((∏i,DyadicPartition.piece (k i) (FiniteFrequencyWindow.coordinates m i):ℝ):ℂ)*
        FiniteFrequencyWindow.nonzero (positiveTerm χ T d p.1 false r) m) := by
  simp only [plus_physical,encode_primal,encode_dual,encode_modulus]
  exact PhysicalFrequencyBand.signed_band_sum k (by positivity) _ (summable_norm χ hT hd p.1 false)

lemma minus_block {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (p : Base) (k : Fin 3 → ℕ) :
    (∑e : Signs,∑w∈StationaryRemainderRange.band q
      (NonoscillatoryDyadicAssembly.dual (encode p k)) (NonoscillatoryDyadicAssembly.modulus (encode p k)),
      ActualMinusPhysicalSum.term χ T d (encode p k) e w)=
      weighted q p (fun r => ∑'m,((∏i,DyadicPartition.piece (k i) (FiniteFrequencyWindow.coordinates m i):ℝ):ℂ)*
        FiniteFrequencyWindow.nonzero (positiveTerm χ T d p.1 true r) m) := by
  simp only [minus_physical,encode_primal,encode_dual,encode_modulus]
  exact PhysicalFrequencyBand.signed_band_sum k (by positivity) _ (summable_norm χ hT hd p.1 true)

/-- Exact original plus blocks, with the injective full Fin7 index image. -/
theorem plus_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (N : ℕ) (S : Finset Base) :
    ActualPlusPhysicalSum.original χ T d (blocks N S)=
      ∑p∈S,weighted q p (fun r => FiniteFrequencyWindow.dyadic N (positiveTerm χ T d p.1 false r)) := by
  rw [ActualPlusPhysicalSum.original,sum_blocks]
  simp_rw [plus_block χ hT hd,weighted_sum]
  rfl

/-- Exact original minus blocks, including reflection and parity in every summand. -/
theorem minus_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (N : ℕ) (S : Finset Base) :
    ActualMinusPhysicalSum.original χ T d (blocks N S)=
      ∑p∈S,weighted q p (fun r => FiniteFrequencyWindow.dyadic N (positiveTerm χ T d p.1 true r)) := by
  rw [ActualMinusPhysicalSum.original,sum_blocks]
  simp_rw [minus_block χ hT hd,weighted_sum]
  rfl

/-- All zero-coordinate patterns appear once in the injective Fin4 image. -/
theorem zero_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Base) :
    PhysicalZeroSum.original χ T d (zeros S)=∑p∈S,weighted q p (fun r =>
      (∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d p.1 false r) m)+
      (∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d p.1 true r) m)) := by
  rw [PhysicalZeroSum.original,sum_zeros]
  apply Finset.sum_congr rfl
  intro p _
  simp only [zeroEncode_primal,zeroEncode_modulus,weighted]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r=0
  · simp [hr,PhysicalZeroSum.term,PhysicalModulusWindow.extend]
  · simp only [PhysicalModulusWindow.extend,dite_eq_right hr]
    exact congrArg (fun z : ℂ => (DyadicPartition.window (((q*r:ℕ):ℝ)/(2:ℝ)^p.2):ℂ)*z)
      (zero_term χ T d p.1 ⟨r,Nat.pos_of_ne_zero hr⟩)

/-- The genuine normalized original Poisson sum at a positive modulus. -/
def positiveOriginal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (p : Base) (b : Bool) (r : ℕ+) : ℂ :=
  let : NeZero r.val := ⟨r.ne_zero⟩
  FrequencyPoissonConsumer.original (r := r.val) χ T d p.1 b

lemma positiveOriginal_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (p : Base) (b : Bool) (r : ℕ+) :
    positiveOriginal χ T d p b r=∑'m,positiveTerm χ T d p.1 b r m := by
  exact FrequencyPoissonConsumer.original_eq_tsum χ hT hd p.1 b

/-- Both original spatial Poisson sums with actual finite primal/modulus windows. -/
def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (S : Finset Base) : ℂ :=
  ∑p∈S,weighted q p (fun r => positiveOriginal χ T d p false r+positiveOriginal χ T d p true r)

/-- Exact identity between the physical finite assembly and the zero/finite-dyadic lattice assembly. -/
theorem assembly_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 0<T) (hd : 0<d) (N : ℕ) (S : Finset Base) :
    ActualPlusPhysicalSum.original χ T d (blocks N S)+
      ActualMinusPhysicalSum.original χ T d (blocks N S)+PhysicalZeroSum.original χ T d (zeros S)=
    ∑p∈S,weighted q p (fun r =>
      ((∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d p.1 false r) m)+
        FiniteFrequencyWindow.dyadic N (positiveTerm χ T d p.1 false r))+
      ((∑'m,FiniteFrequencyWindow.zero (positiveTerm χ T d p.1 true r) m)+
        FiniteFrequencyWindow.dyadic N (positiveTerm χ T d p.1 true r))) := by
  rw [plus_sum χ hT hd,minus_sum χ hT hd,zero_sum]
  simp only [weighted_add,Finset.sum_add_distrib]
  ring

end DirichletWeylBound.PhysicalPoissonBridge
