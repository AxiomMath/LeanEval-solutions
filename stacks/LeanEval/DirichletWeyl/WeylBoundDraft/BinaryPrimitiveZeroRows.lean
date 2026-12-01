module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveMatrices

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveZeroRows
open Complex UpperHalfPlane BinaryLatticeGCD BinaryPrimitiveMatrices

/-- The two primitive zero-lower-left rows, with both integral central signs retained. -/
def positive : Primitive := ⟨![1,0],by simp⟩
def negative : Primitive := ⟨![-1,0],by simp⟩

lemma positive_ne_negative : positive≠negative := by
  intro h
  have h0 := congrArg (fun n : Primitive=>n.val 0) h
  norm_num [positive,negative] at h0

lemma zero_iff (n : Primitive) : n.val 1=0 ↔ n=positive ∨ n=negative := by
  constructor
  · intro h
    have hd : (n.val 0).natAbs=1 := by simpa only [h,Int.gcd_zero_right] using n.property
    rcases Int.natAbs_eq_iff.mp hd with he | he
    · left
      apply Subtype.ext
      funext i
      fin_cases i
      · exact he
      · exact h
    · right
      apply Subtype.ext
      funext i
      fin_cases i
      · exact he
      · exact h
  · rintro (rfl | rfl) <;> rfl

lemma positive_height (z : ℍ) : (representative positive • z).im=z.im := by
  rw [PoincareSeries.im_smul,PoincareSeries.normSq_denominator]
  norm_num [representative,positive]

lemma negative_height (z : ℍ) : (representative negative • z).im=z.im := by
  rw [PoincareSeries.im_smul,PoincareSeries.normSq_denominator]
  norm_num [representative,negative]

/-- The literal zero-lower-left contribution of the actual primitive-height series. -/
def zeroHeight (K : ℤ→ℤ→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' n : Primitive,if n.val 1=0 then K (n.val 1) (n.val 0)*((representative n • z).im:ℂ)^s else 0

lemma zeroHeight_eq (K : ℤ→ℤ→ℂ) (z : ℍ) (s : ℂ) :
    zeroHeight K z s=(K 0 1+K 0 (-1))*(z.im:ℂ)^s := by
  classical
  unfold zeroHeight
  rw [tsum_eq_sum (s:={positive,negative}) (fun n hn=>?_)]
  · rw [Finset.sum_insert (by simp [positive_ne_negative]),Finset.sum_singleton]
    simp only [positive_height,negative_height]
    change K 0 1*(z.im:ℂ)^s+K 0 (-1)*(z.im:ℂ)^s=_
    ring
  · apply ite_eq_right
    intro hz
    exact hn (by simpa only [Finset.mem_insert,Finset.mem_singleton] using (zero_iff n).mp hz)

end DirichletWeylBound.BinaryPrimitiveZeroRows
