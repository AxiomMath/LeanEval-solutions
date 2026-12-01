module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenBilinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowPlusFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOppositeGramIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowBilinearGeometry
open Real Complex MeasureTheory Set OriginalKLLowTest OriginalLowPlusFinite OriginalReflectionParity
open scoped ComplexConjugate

/-- Same-sign geometry for two independent finite twisted families; the pair value retains
its exact collision diagonal and its full transformed positive-modulus series. -/
def same (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {κ ι : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) : ℂ :=
  ∑j∈u,∑i∈s,conj (amplitude χ b m j)*amplitude χ a n i*OriginalLowPlusGram.value T χ (n i) (m j)

/-- Full opposite-sign geometry with the literal signed original Kloosterman series. -/
def opposite (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {κ ι : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) : ℂ :=
  ∑j∈u,∑i∈s,conj (amplitude χ b m j)*amplitude χ a n i*
    (∑'r:ℕ+,OriginalOppositeModulusLimit.term χ (n i) (m j) (seed T) (seed T) r)

/-- The actual even two-family geometry is half the complex same-plus-opposite expression. -/
def geometry (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {κ ι : Type*}
    (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) : ℂ :=
  (same T χ s a n u b m+opposite T χ s a n u b m)/2

/-- Every actual opposite-sign pair series is absolutely convergent. -/
lemma summable_opposite (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    Summable (fun r:ℕ+ => ‖OriginalOppositeModulusLimit.term χ n m (seed T) (seed T) r‖) := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  simpa only [←seed_eq T hT] using OriginalOppositeModulusLimit.summable_norm
    (profile T hT) (profile T hT) (LowTestSeedExponential.integrable_moment T hT) hb n m hn hm χ

/-- Literal opposite-sign pair equals the genuine reflection cross inner product. -/
lemma cross_pair (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    inner ℂ (OriginalNoncompactPoincare.vector χ m hm (seed T) (OriginalLowTestHilbert.continuous_seed T hT))
      (OriginalReflection.operator χ (OriginalNoncompactPoincare.vector χ n hn (seed T)
        (OriginalLowTestHilbert.continuous_seed T hT)))=
      ∑'r:ℕ+,OriginalOppositeModulusLimit.term χ n m (seed T) (seed T) r := by
  obtain ⟨C,hC,hb⟩ := LowTestSeedExponential.global_bound T hT
  have he := (isometry T hT).1
  rw [seed_eq T hT] at he
  have H := OriginalOppositeGramIdentity.cross_inner (profile T hT) (profile T hT).continuous
    (LowTestSeedExponential.integrable_moment T hT) hC hb he χ n m hn hm
  simpa only [←seed_eq T hT,OriginalNoncompactOppositeGram.negativeVector] using H

variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ ι : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
    (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) (hm : ∀j,0<m j)

/-- The two independent actual finite families have the literal full same-sign pairing. -/
lemma same_inner :
    inner ℂ (OriginalLowTestHilbert.vector T hT χ u b m hm)
      (OriginalLowTestHilbert.vector T hT χ s a n hn)=same T χ s a n u b m := by
  unfold OriginalLowTestHilbert.vector OriginalNoncompactFiniteVector.value same
  rw [sum_inner]
  simp only [inner_smul_left,inner_sum,inner_smul_right,amplitude]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [OriginalLowPlusGram.inner_eq T hT χ (n i) (m j) (hn i) (hm j)]
  ring

/-- Reflection in the right family gives the literal full opposite-sign pairing. -/
lemma opposite_inner :
    inner ℂ (OriginalLowTestHilbert.vector T hT χ u b m hm)
      (OriginalReflection.operator χ (OriginalLowTestHilbert.vector T hT χ s a n hn))=
        opposite T χ s a n u b m := by
  unfold OriginalLowTestHilbert.vector OriginalNoncompactFiniteVector.value opposite
  rw [map_sum,sum_inner]
  simp only [map_smul,inner_smul_left,inner_sum,inner_smul_right,amplitude]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [cross_pair T hT χ (n i) (m j) (hn i) (hm j)]
  ring

/-- Exact even pairing for independent finite families, preserving the complex half factor. -/
theorem even_inner :
    inner ℂ (evenPart χ (OriginalLowTestHilbert.vector T hT χ u b m hm))
      (evenPart χ (OriginalLowTestHilbert.vector T hT χ s a n hn))=geometry T χ s a n u b m := by
  rw [OriginalEvenBilinear.half_inner,same_inner T hT χ s a n hn u b m hm,
    opposite_inner T hT χ s a n hn u b m hm]
  rfl

end DirichletWeylBound.OriginalLowBilinearGeometry
