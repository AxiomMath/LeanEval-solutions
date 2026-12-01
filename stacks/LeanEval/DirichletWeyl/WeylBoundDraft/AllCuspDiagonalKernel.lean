module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspDiagonalKernel
open Complex MeasureTheory AllCuspLogPackets AllCuspKernelTerms AllCuspStabilizer
open HorizontalMeanPartition
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine effective cusp stabilizer is parametrized without a central factor of two. -/
def translationEquiv (i : SingularCusp χ) : ℤ ≃ stabilizer χ i :=
  Equiv.ofBijective (fun n => ⟨translation χ i n,translation_mem χ i n⟩)
    ⟨fun _ _ h => translation_injective χ i (congrArg Subtype.val h),fun a => by
      obtain ⟨n,hn⟩ := (stabilizer_range χ i ▸ a.property : a.val ∈ Set.range (translation χ i))
      exact ⟨n,Subtype.ext hn⟩⟩

lemma cutoff_zero (x : ℝ) (hx : x ∈ Set.Icc 0 1) (n : ℤ) (hn : n ∉ ({0,1} : Finset ℤ)) :
    cutoff (x+n)=0 := by
  have hn0 : n≠0 := fun h => hn (by simp [h])
  have hn1 : n≠1 := fun h => hn (by simp [h])
  have hcases : n≤-1 ∨ 2≤n := by omega
  rcases hcases with h | h
  · apply cutoff_eq_zero_of_nonpos
    have hc : (n:ℝ)≤-1 := by exact_mod_cast h
    linarith [hx.2]
  · apply cutoff_eq_zero_of_two_le
    have hc : (2:ℝ)≤n := by exact_mod_cast h
    linarith [hx.1]

/-- Exactly two adjacent translates contribute on the closed unit interval. -/
lemma sum_cutoff (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (∑' n : ℤ, (cutoff (x+n):ℂ))=1 := by
  rw [tsum_eq_sum (s:=({0,1}:Finset ℤ)) (fun n hn => by rw [cutoff_zero x hx n hn]; simp)]
  simpa only [Finset.sum_insert (by simp : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton,
    Int.cast_zero,add_zero,Int.cast_one,← Complex.ofReal_add,Complex.ofReal_one] using
    congrArg (fun r : ℝ => (r:ℂ)) (cutoff_add_one hx)

/-- The actual stabilizer contribution before its horizontal mean is taken. -/
def diagonalPoint (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (x r : ℝ) : ℂ :=
  ∑' a : stabilizer χ i, term χ i i g a.val x r

lemma diagonalPoint_eq (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (x r : ℝ) (hx : x ∈ Set.Icc 0 1) :
    diagonalPoint χ i g x r=(Real.exp (r/2):ℂ)*g.val r := by
  rw [diagonalPoint,← (translationEquiv χ i).tsum_eq]
  change (∑' n : ℤ, term χ i i g (translation χ i n) x r)=_
  simp_rw [term_translation]
  rw [tsum_mul_right,tsum_mul_right,sum_cutoff x hx,one_mul]

/-- The actual logarithmic stabilizer mean, with the same half-density as the full kernel. -/
def diagonal (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) : ℂ :=
  (Real.exp (-r/2):ℂ) * ∫ x in (0:ℝ)..1, conj (diagonalPoint χ i g x r)

/-- The stabilizer part is exactly the identity operator on logarithmic tests. -/
theorem diagonal_eq (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (r : ℝ) :
    diagonal χ i g r=conj (g.val r) := by
  unfold diagonal
  have hi : (∫ x in (0:ℝ)..1, conj (diagonalPoint χ i g x r))=
      conj ((Real.exp (r/2):ℂ)*g.val r) := by
    calc
      _ = ∫ x in (0:ℝ)..1, conj ((Real.exp (r/2):ℂ)*g.val r) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
        simp only [diagonalPoint_eq χ i g x r hx]
      _ = _ := by simp
  rw [hi,map_mul,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  rw [show -r/2+r/2=0 by ring,Real.exp_zero,Complex.ofReal_one,one_mul]

end DirichletWeylBound.AllCuspDiagonalKernel
