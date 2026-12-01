module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteOriginalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPoissonTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalModulusWindow
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodSets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodModulus
open Complex PhysicalDyadicIndices

/-- The literal original finite complementary-modulus band, on positive moduli. -/
def windowSum (q h : ℕ) (f : ℕ+ → ℂ) : ℂ :=
  ∑r∈ZeroDyadicAssembly.moduli q ((2:ℝ)^h),PhysicalModulusWindow.extend
    (fun r => (DyadicPartition.piece h (((q*r.val:ℕ):ℝ)):ℂ)*f r) r

lemma windowSum_eq_tsum {q : ℕ} [NeZero q] (h : ℕ) (f : ℕ+ → ℂ) :
    windowSum q h f=∑'r : ℕ+,(DyadicPartition.piece h (((q*r.val:ℕ):ℝ)):ℂ)*f r :=
  PhysicalModulusWindow.sum_eq_tsum (by positivity) f

lemma windowSum_add (q h : ℕ) (f g : ℕ+ → ℂ) :
    windowSum q h (fun r => f r+g r)=windowSum q h f+windowSum q h g := by
  unfold windowSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend
  split_ifs <;> ring

lemma windowSum_sum {α : Type*} (q h : ℕ) (S : Finset α) (f : α → ℕ+ → ℂ) :
    windowSum q h (fun r => ∑a∈S,f a r)=∑a∈S,windowSum q h (f a) := by
  unfold windowSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend
  split_ifs <;> simp [Finset.mul_sum]

lemma windowSum_mul (q h : ℕ) (a : ℂ) (f : ℕ+ → ℂ) :
    windowSum q h (fun r => a*f r)=a*windowSum q h f := by
  unfold windowSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend
  split_ifs <;> ring

lemma windowSum_zero (q h : ℕ) : windowSum q h (fun _ => 0)=0 := by
  simp [windowSum,PhysicalModulusWindow.extend]

lemma windowSum_low {q : ℕ} [NeZero q] {h : ℕ} (hlow : (2:ℝ)^h<(q:ℝ)/2) (f : ℕ+ → ℂ) :
    windowSum q h f=0 := by
  rw [windowSum_eq_tsum]
  simp only [DyadicPartition.piece,NaturalGoodSets.low_window_zero hlow,Complex.ofReal_zero,zero_mul,tsum_zero]

/-- No omitted low center contributes to the actual positive modulus series. -/
lemma sum_centers {q : ℕ} [NeZero q] (N : ℕ) (f : ℕ+ → ℂ) :
    (∑h∈Finset.range N,windowSum q h f)=∑h∈NaturalGoodSets.centers q N,windowSum q h f := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro h hh hn
  have hlow : (2:ℝ)^h<(q:ℝ)/2 := by
    have : ¬(q:ℝ)/2≤(2:ℝ)^h := fun hl => hn (Finset.mem_filter.mpr ⟨hh,hl⟩)
    exact lt_of_not_ge this
  exact windowSum_low hlow f

/-- Original spatial sum on a positive complementary modulus. -/
def original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (d : ℕ)
    (s : DyadicSeries.Scale) (b : Bool) (r : ℕ+) : ℂ :=
  let : NeZero r.val := ⟨r.ne_zero⟩
  FrequencyPoissonConsumer.original (r:=r.val) χ T d s b

lemma original_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (d : ℕ) (p : Base) :
    windowSum q p.2 (fun r => original χ T d p.1 false r+original χ T d p.1 true r)=
      ∑r∈ZeroDyadicAssembly.moduli q ((2:ℝ)^p.2),
        (DyadicPartition.window (((q*r:ℕ):ℝ)/(2:ℝ)^p.2):ℂ)*
          (FiniteOriginalPoisson.originalTerm χ T d p.1 r false+
            FiniteOriginalPoisson.originalTerm χ T d p.1 r true) := by
  unfold windowSum
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend original FiniteOriginalPoisson.originalTerm
  split_ifs
  · simp
  · rfl

/-- Exact finite original total expressed on Base, with all actual coefficients unchanged. -/
lemma finite_original_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (D : ℕ) (S : ℕ → Finset Base) :
    FiniteOriginalPoisson.original χ T D (fun d => zeros (S d))=
      ∑d∈Finset.Icc 1 D,if d.Coprime q then (PrimalOuterDecay.coefficient d:ℂ)*
        ∑p∈S d,windowSum q p.2 (fun r => original χ T d p.1 false r+original χ T d p.1 true r) else 0 := by
  unfold FiniteOriginalPoisson.original FinitePoissonSum.total
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with hd
  · rw [sum_zeros]
    simp only [PhysicalPoissonTerms.zeroEncode_primal,PhysicalPoissonTerms.zeroEncode_modulus,
      original_window,PrimalOuterDecay.coefficient,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_one]
    simp only [div_eq_mul_inv,mul_comm]
    ring
  · simp

end DirichletWeylBound.NaturalGoodModulus
