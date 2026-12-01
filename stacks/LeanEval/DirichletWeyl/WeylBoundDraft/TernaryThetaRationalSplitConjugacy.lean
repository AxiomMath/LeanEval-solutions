module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiniteSplitOrbits

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRationalSplitConjugacy
open Matrix TernaryTraceZero TernaryThetaEffectiveOrbits TernaryThetaFiniteSplitOrbits
open scoped MatrixGroups
variable {q : ℕ}

/-- The genuine integral conjugating matrix, retaining both integral split classes. -/
def integral (w : Fiber (q*q) 0 1) : SL(2,ℤ) :=
  Classical.choose (IntegralSplitConjugacy.two_classes (embedding w).val (embedding w).property)

def parity (w : Fiber (q*q) 0 1) : ℤ :=
  Classical.choose (Classical.choose_spec
    (IntegralSplitConjugacy.two_classes (embedding w).val (embedding w).property))

lemma parity_cases (w : Fiber (q*q) 0 1) : parity w=0 ∨ parity w=1 :=
  (Classical.choose_spec (Classical.choose_spec
    (IntegralSplitConjugacy.two_classes (embedding w).val (embedding w).property))).1

lemma integral_conjugate (w : Fiber (q*q) 0 1) :
    conjugate (integral w) ![1,parity w,0]=(embedding w).val :=
  (Classical.choose_spec (Classical.choose_spec
    (IntegralSplitConjugacy.two_classes (embedding w).val (embedding w).property))).2

/-- The half-integral translation required by the second integral split class. -/
def upper (r : ℚ) : SL(2,ℚ) := ⟨!![1,r;0,1],by simp [Matrix.det_fin_two_of]⟩

def rational (w : Fiber (q*q) 0 1) : SL(2,ℚ) :=
  SpecialLinearGroup.map (Int.castRingHom ℚ) (integral w)*upper (-(parity w:ℚ)/2)

lemma conjugate_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SL(2,R)) (v : Fin 3→R) :
    conjugate (SpecialLinearGroup.map f g) (fun i=>f (v i))=fun i=>f (conjugate g v i) := by
  have ht : f (2:R)=(2:S) := by
    rw [show (2:R)=1+1 by ring,map_add,map_one]
    ring
  ext i
  fin_cases i <;> simp [conjugate,SpecialLinearGroup.map_apply_coe,ht]

lemma upper_conjugate (e : ℤ) :
    conjugate (upper (-(e:ℚ)/2)) ![1,0,0]=![1,(e:ℚ),0] := by
  ext i
  fin_cases i <;> simp [conjugate,upper]
  ring

/-- Every original representative is rationally conjugate to the diagonal, including class one. -/
lemma rational_conjugate (w : Fiber (q*q) 0 1) :
    conjugate (rational w) ![1,0,0]=fun i=>((embedding w).val i:ℚ) := by
  rw [rational,conjugate_mul,upper_conjugate]
  have h := conjugate_map (Int.castRingHom ℚ) (integral w) ![1,parity w,0]
  have hv : (fun i=>(Int.castRingHom ℚ) (![1,parity w,0] i))=![1,(parity w:ℚ),0] := by
    ext i
    fin_cases i <;> simp
  rw [hv,integral_conjugate] at h
  exact h

/-- The denominator-two bound is explicit, not discarded by the rational action. -/
lemma twice_entry (w : Fiber (q*q) 0 1) (i j : Fin 2) :
    2*rational w i j=(if j=0 then (2*integral w i 0:ℤ)
      else 2*integral w i 1-parity w*integral w i 0:ℤ) := by
  change 2*((SpecialLinearGroup.map (Int.castRingHom ℚ) (integral w)).val*
    (upper (-(parity w:ℚ)/2)).val) i j=_
  fin_cases j <;> simp [upper,SpecialLinearGroup.map_apply_coe,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

def real (w : Fiber (q*q) 0 1) : SL(2,ℝ) :=
  SpecialLinearGroup.map (Rat.castHom ℝ) (rational w)

lemma real_conjugate (w : Fiber (q*q) 0 1) :
    conjugate (real w) ![1,0,0]=fun i=>((embedding w).val i:ℝ) := by
  have h := conjugate_map (Rat.castHom ℝ) (rational w) ![1,0,0]
  have hv : (fun i=>(Rat.castHom ℝ) (![1,0,0] i))=![1,0,0] := by
    ext i
    fin_cases i <;> simp
  rw [hv,rational_conjugate] at h
  simpa [real] using h

variable [NeZero q]

lemma point_eq_conjugate (w : Fiber (q*q) 0 1) :
    TernaryThetaCosetKernel.point (q*q) 0 w=conjugate (real w) ![1,0,0] := by
  rw [real_conjugate,TernaryThetaCosetRegularity.point_zero]
  rfl

end DirichletWeylBound.TernaryThetaRationalSplitConjugacy
