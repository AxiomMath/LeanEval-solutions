module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalGoodSets
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePrimalPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualNaturalWindow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalGoodSeries
open Complex PrimalPositiveLattice UncutPrimalTerms NaturalAdmissibleScales NaturalDyadicSeries

/-- Reorder d,n,s without changing any multiplicity. -/
def reorder : ((ℕ+ × DyadicSeries.Scale) × (Fin 3 → ℕ+)) ≃ RefinedIndex where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun w := ((w.1.1,w.2),w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma reorder_apply (w : (ℕ+ × DyadicSeries.Scale) × (Fin 3 → ℕ+)) :
    reorder w=((w.1.1,w.2),w.1.2) := rfl

lemma sum_reorder {f : RefinedIndex → ℂ} (hf : Summable f) :
    (∑'w,f w)=∑'d : ℕ+,∑'s : DyadicSeries.Scale,∑'n : Fin 3 → ℕ+,f ((d,n),s) := by
  have hs := hf.comp_injective reorder.injective
  calc
    _ = ∑'w,f (reorder w) := (reorder.tsum_eq f).symm
    _ = ∑'p : ℕ+ × DyadicSeries.Scale,∑'n,f (reorder (p,n)) := hs.tsum_prod
    _ = _ := by simpa only [Function.comp_def,reorder_apply] using hs.prod.tsum_prod

lemma summable_kept {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (b : Bool) :
    Summable (fun w => ‖kept q T η (term (r:=r) χ T b) w‖) := by
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hq' : (1:ℝ)<q := by linarith
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (((q*r:ℕ):ℝ)) hq'
  exact (ActualNaturalWindow.absolute_series L q r χ T η hq hT hTq hL.le b).2.2.1

/-- One actual normalized original spatial block with both natural and arithmetic masks. -/
def block {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (d : ℕ+) (s : DyadicSeries.Scale) (b : Bool) : ℂ := by
  classical
  exact if Good q T η d s then
    (if d.val.Coprime q then (PrimalOuterDecay.coefficient d.val:ℂ)*
      FrequencyPoissonConsumer.original (r:=r) χ T d s b else 0) else 0

lemma sum_kept_block {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (d : ℕ+) (s : DyadicSeries.Scale) (b : Bool) :
    (∑'n : Fin 3 → ℕ+,kept q T η (term (r:=r) χ T b) ((d,n),s))=block (r:=r) χ T η d s b := by
  classical
  by_cases hg : Good q T η d s
  · simp only [kept,block,hg,ite_true,refined,value]
    exact PositivePrimalPoisson.sum_refined_eq_original χ T d s b
  · simp only [kept,block,hg,ite_false,tsum_zero]

/-- The actual finite-good spatial row, with 2/d and d-coprimality preserved. -/
def row {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (d : ℕ) (b : Bool) : ℂ :=
  if d.Coprime q then (PrimalOuterDecay.coefficient d:ℂ)*
    ∑s∈NaturalGoodSets.scales q T η d,FrequencyPoissonConsumer.original (r:=r) χ T d s b else 0

lemma sum_block_eq_row {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 0≤T) (hTq : T≤q) (hη : η≤1) (d : ℕ+) (b : Bool) :
    (∑'s,block (r:=r) χ T η d s b)=row (r:=r) χ T η d.val b := by
  have hd : (1:ℝ)≤d := by exact_mod_cast d.property
  calc
    _ = ∑s∈NaturalGoodSets.scales q T η d,block (r:=r) χ T η d s b := by
      apply tsum_eq_sum
      intro s hs
      have hg : ¬Good q T η d s := fun hg => hs ((NaturalGoodSets.mem_scales hq hT hTq hη hd).mpr hg)
      simp only [block,hg,ite_false]
    _ = _ := by
      unfold row
      split_ifs with hc
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        unfold block
        split_ifs with hg
        · rfl
        · exact (hg (NaturalGoodSets.mem_scales_good hs)).elim
      · apply Finset.sum_eq_zero
        intro s _
        unfold block
        split_ifs <;> rfl

lemma row_zero {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (b : Bool) : row (r:=r) χ T η 0 b=0 := by
  simp only [row,PrimalOuterDecay.coefficient,Nat.cast_zero,div_zero,mul_zero,Complex.ofReal_zero,zero_mul,ite_self]

lemma row_zero_of_gt {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 0≤T) (hTq : T≤q) (hη : η≤1) {d : ℕ} (hd : q^3<d) (b : Bool) :
    row (r:=r) χ T η d b=0 := by
  have he : NaturalGoodSets.scales q T η d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hh := NaturalGoodBounds.d_le_cube hq hT hTq hη (by positivity : (0:ℝ)≤d) s
      (NaturalGoodSets.mem_scales_good hs)
    have hh' : d≤q^3 := by exact_mod_cast hh
    omega
  simp only [row,he,Finset.sum_empty,mul_zero,ite_self]

/-- Full absolutely summed good dyadic series equals its literal canonical finite spatial sum. -/
theorem sum_kept_eq_finite {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T η : ℝ) (hq : 2≤q) (hT : 1≤T) (hTq : T≤q) (hη : η≤1) (b : Bool) :
    (∑'w,kept q T η (term (r:=r) χ T b) w)=∑d∈Finset.Icc 1 (q^3),row (r:=r) χ T η d b := by
  rw [sum_reorder (summable_kept χ T η hq hT hTq b).of_norm]
  simp only [sum_kept_block,sum_block_eq_row χ T η hq (by linarith) hTq hη]
  have he : (∑'d : ℕ+,row (r:=r) χ T η d.val b)=∑'d : ℕ,row (r:=r) χ T η d b := by
    apply (show Function.Injective (fun d : ℕ+ => d.val) from Subtype.val_injective).tsum_eq (f:=fun d : ℕ => row (r:=r) χ T η d b)
    intro d hd
    have hd0 : d≠0 := by intro hz;subst d;exact hd (row_zero χ T η b)
    exact ⟨⟨d,Nat.pos_of_ne_zero hd0⟩,rfl⟩
  rw [he]
  apply tsum_eq_sum
  intro d hd
  by_cases hd0 : d=0
  · subst d;exact row_zero χ T η b
  · have hgt : q^3<d := by simp only [Finset.mem_Icc] at hd;omega
    exact row_zero_of_gt χ T η hq (by linarith) hTq hη hgt b

end DirichletWeylBound.NaturalGoodSeries
