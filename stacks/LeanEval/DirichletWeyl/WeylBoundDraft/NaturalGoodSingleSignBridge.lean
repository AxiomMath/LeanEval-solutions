module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSingleSignPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodSingleSignBridge
open Complex NaturalGoodModulus PhysicalDyadicIndices

/-- One actual original sign on its finite complementary-modulus window. -/
theorem original_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (d : ℕ) (p : Base) (b : Bool) :
    windowSum q p.2 (fun r => original χ T d p.1 b r)=
      ∑r∈ZeroDyadicAssembly.moduli q ((2:ℝ)^p.2),
        (DyadicPartition.window (((q*r:ℕ):ℝ)/(2:ℝ)^p.2):ℂ)*
          FiniteOriginalPoisson.originalTerm χ T d p.1 r b := by
  unfold windowSum
  apply Finset.sum_congr rfl
  intro r _
  unfold PhysicalModulusWindow.extend original FiniteOriginalPoisson.originalTerm
  split_ifs
  · simp
  · rfl

/-- Exact finite spatial original sum for one sign, including2/d and coprimality. -/
theorem finite_original_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (D : ℕ) (S : ℕ → Finset Base) (b : Bool) :
    FiniteSingleSignPoisson.original χ T D (fun d => zeros (S d)) b=
      ∑d∈Finset.Icc 1 D,if d.Coprime q then (PrimalOuterDecay.coefficient d:ℂ)*
        ∑p∈S d,windowSum q p.2 (fun r => original χ T d p.1 b r) else 0 := by
  rw [FiniteSingleSignPoisson.original,FiniteSingleSignSum.total_eq]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · rw [sum_zeros]
    simp only [PhysicalPoissonTerms.zeroEncode_primal,PhysicalPoissonTerms.zeroEncode_modulus,
      original_window,PrimalOuterDecay.coefficient,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_one]
    ring
  · rfl

/-- Each actual natural-good sign series has the true finite original spatial support. -/
theorem kept_finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (hη : η≤1) (b : Bool) (r : ℕ+) :
    OriginalSignSeries.kept χ T η b r=
      ∑d∈Finset.Icc 1 (q^3),if d.Coprime q then (PrimalOuterDecay.coefficient d:ℂ)*
        ∑s∈NaturalGoodSets.scales q T η d,original χ T d s b r else 0 := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  exact NaturalGoodSeries.sum_kept_eq_finite (r:=r.val) χ T η hq hT hTq hη b

/-- Canonical natural-good finite windows are exactly original finite single-sign spatial sums. -/
theorem value_eq_original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (hη : η≤1) (N : ℕ) (b : Bool) :
    ModulusWindowSum.value q N (OriginalSignSeries.kept χ T η b)=
      FiniteSingleSignPoisson.original χ T (q^3)
        (fun d => zeros (NaturalGoodSets.bases q T η N d)) b := by
  rw [finite_original_eq]
  have hv : ModulusWindowSum.value q N (OriginalSignSeries.kept χ T η b)=
      ∑h∈Finset.range N,windowSum q h (OriginalSignSeries.kept χ T η b) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [windowSum_eq_tsum]
    simp only [Nat.cast_mul]
  rw [hv,funext (kept_finite χ T η hq hT hTq hη b)]
  simp_rw [windowSum_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · simp only [windowSum_mul,windowSum_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold NaturalGoodSets.bases
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum,← Finset.mul_sum,sum_centers]
  · simp only [windowSum_zero,Finset.sum_const_zero]

end DirichletWeylBound.NaturalGoodSingleSignBridge
