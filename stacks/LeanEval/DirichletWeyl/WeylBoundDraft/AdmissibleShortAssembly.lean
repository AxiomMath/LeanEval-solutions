module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicTailSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortModulus
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPositiveLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAssembly
open Complex MeasureTheory CoupledPoissonWeight MultidimensionalPoisson KloostermanPoisson
open UncutPrimalTerms AdmissibleShortDyadicPoisson

/-- Positive-primal reindexing for the literal newtest dyadic weight. -/
lemma positive_sum {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ)(s : DyadicSeries.Scale)(b : Bool) :
    (∑'n : Fin 3→ℕ+,primal (r:=r) χ T Δ d s b (integerPoint n))=
      ∑'m : Fin 3→ℤ,primal (r:=r) χ T Δ d s b m := by
  apply AdmissibleShortPositiveLattice.integerPoint_injective.tsum_eq
  intro m hm
  apply AdmissibleShortPositiveLattice.integerPoint_range
  have hbox : m∈primalWindow s := by
    by_contra hbox
    exact hm (primal_eq_zero_off χ T Δ d s b hbox)
  intro i
  have hi := ((mem_primalWindow s m).mp hbox i).1
  have hp : (0:ℝ)<m i := (div_pos (DyadicPoisson.scales_pos s i) (by norm_num)).trans_le hi
  exact_mod_cast hp

lemma refined_sample {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T Δ : ℝ)(d : ℕ+)(s : DyadicSeries.Scale)(b : Bool)(n : Fin 3→ℕ+) :
    (DyadicPoisson.value s (point n):ℂ)*AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ (d,n)=
      if d.val.Coprime q then (PrimalOuterDecay.coefficient d.val:ℂ)*primal (r:=r) χ T Δ d s b (integerPoint n) else 0 := by
  rw [primal,AdmissibleShortDyadicWeight.weight_eq_actual,latticePoint_eq,AdmissibleShortPrimal.dyadic_sample]
  simp only [AdmissibleShortPrimal.fixedTerm,primalCoefficient]
  split_ifs <;> ring

/-- The unchanged outer factor (1/2)*(4/d)=2/d and d-coprimality are part of the assembly. -/
def block {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T Δ : ℝ)(b : Bool)(v : DyadicTailSummation.Index) : ℂ :=
  if (v.1+1).Coprime q then (PrimalOuterDecay.coefficient (v.1+1):ℂ)*
    ∑'m,term (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m else 0

lemma sum_refined {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (T : ℝ){Δ : ℝ}(hΔ : 0<Δ)(v : DyadicTailSummation.Index)(b : Bool) :
    (∑'n : Fin 3→ℕ+,(DyadicPoisson.value v.2 (point n):ℂ)*
      AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ ((⟨v.1+1,Nat.succ_pos _⟩:ℕ+),n))=block (r:=r) χ T Δ b v := by
  have he : (fun n : Fin 3→ℕ+ => (DyadicPoisson.value v.2 (point n):ℂ)*
      AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ ((⟨v.1+1,Nat.succ_pos _⟩:ℕ+),n)) =
      fun n => if (v.1+1).Coprime q then (PrimalOuterDecay.coefficient (v.1+1):ℂ)*
        primal (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b (integerPoint n) else 0 := by
    funext n
    exact refined_sample χ T Δ (⟨v.1+1,Nat.succ_pos _⟩:ℕ+) v.2 b n
  rw [he]
  simp only [block]
  split_ifs
  · rw [tsum_mul_left,positive_sum,poisson χ T hΔ (by positivity)]
  · simp only [tsum_zero]

/-- Enumeration of every positive d exactly once. -/
def positiveEquiv : ℕ≃ℕ+ := Equiv.pnatEquivNat.symm

/-- Exact reordering from d,n,scale to d,scale,n. -/
def reorder : (DyadicTailSummation.Index×(Fin 3→ℕ+))≃(PrimalPositiveLattice.Index×DyadicSeries.Scale) where
  toFun w := ((positiveEquiv w.1.1,w.2),w.1.2)
  invFun w := ((positiveEquiv.symm w.1.1,w.2),w.1.2)
  left_inv w := by simp
  right_inv w := by simp

lemma summable_fixed_norm {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (b : Bool){T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T) :
    Summable (fun v => ‖AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ v‖) := by
  have hs := (AdmissibleShortModulus.summable_norm χ b hΔ hDT).prod_factor (⟨r,NeZero.pos r⟩:ℕ+)
  exact hs

lemma summable_refined {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (b : Bool){T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T) :
    Summable (fun w : PrimalPositiveLattice.Index×DyadicSeries.Scale =>
      ‖(DyadicPoisson.value w.2 (point w.1.2):ℂ)*AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ w.1‖) := by
  have hs := DyadicSeries.summable_dyadic (AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ)
    (summable_fixed_norm χ b hΔ hDT) (fun v i => point v.2 i) (fun v i => point_one_le v.2 i)
  simpa only [DyadicPoisson.value,Complex.real_smul] using hs

/-- The complete absolutely convergent primal series equals its genuine newtest Poisson blocks. -/
theorem fixed_eq_blocks {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (b : Bool){T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T) :
    (∑'v,AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ v)=∑'v,block (r:=r) χ T Δ b v := by
  let f := fun w : PrimalPositiveLattice.Index×DyadicSeries.Scale =>
    (DyadicPoisson.value w.2 (point w.1.2):ℂ)*AdmissibleShortPrimal.fixedTerm (r:=r) χ b T Δ w.1
  have hs : Summable (fun w => ‖f w‖) := summable_refined χ b hΔ hDT
  have hr := hs.comp_injective reorder.injective
  calc
    _ = ∑'w,f w := by
      rw [hs.of_norm.tsum_prod]
      apply tsum_congr
      intro v
      simp only [f,tsum_mul_right]
      rw [←Complex.ofReal_tsum,
        DyadicPoisson.tsum_value (point v.2) (point_one_le v.2),Complex.ofReal_one,one_mul]
    _ = ∑'w,f (reorder w) := (reorder.tsum_eq f).symm
    _ = ∑'v,∑'n,f (reorder (v,n)) := hr.of_norm.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro v
      exact sum_refined χ T (zero_lt_one.trans_le hΔ) v b

lemma summable_blocks_norm {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)
    (b : Bool){T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T) :
    Summable (fun v => ‖block (r:=r) χ T Δ b v‖) := by
  have hr := (summable_refined (r:=r) χ b hΔ hDT).comp_injective reorder.injective
  apply hr.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro v
  rw [←sum_refined χ T (zero_lt_one.trans_le hΔ) v b]
  exact norm_tsum_le_tsum_norm (hr.prod_factor v)

end DirichletWeylBound.AdmissibleShortAssembly
