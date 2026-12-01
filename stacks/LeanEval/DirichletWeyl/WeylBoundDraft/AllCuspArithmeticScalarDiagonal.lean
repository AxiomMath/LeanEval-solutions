module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspProjectedFrame

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspArithmeticScalarDiagonal
open Classical Complex AllCuspResidueGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual original arithmetic Gram has only equal-scalar sectors. -/
lemma contraction (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    AllCuspArithmeticGram.arithmetic χ s n m hn hm=
      ∑ ψ : DirichletCharacter ℂ q,∑ y : ZMod q×ZMod q,∑ x : ZMod q×ZMod q,
        (response (q:=q) (conj s) (-n) (neg_ne_zero.mpr hn) x/ψ.LFunction (2*conj s))*
        conj (response (q:=q) (conj s) (-m) (neg_ne_zero.mpr hm) y/ψ.LFunction (2*conj s))*
        matrix χ ψ ψ x y := by
  rw [AllCuspResidueGram.contraction]
  apply Finset.sum_congr rfl
  intro ψ _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single ψ]
  · intro φ _ hφ
    apply Finset.sum_eq_zero
    intro x _
    rw [AllCuspProjectedFrame.matrix_cross χ φ ψ hφ,mul_zero]
  · simp

/-- Exact critical amplitude contraction after genuine cusp-index scalar orthogonality. -/
lemma amplitude (t : ℝ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) n m hn hm=
      ((Real.cosh (Real.pi*t):ℂ)/(q:ℂ)^2)*
      conj (AllCuspArithmeticGram.mode t n)*AllCuspArithmeticGram.mode t m*
      (∑ ψ : DirichletCharacter ℂ q,∑ y : ZMod q×ZMod q,∑ x : ZMod q×ZMod q,
        (response (q:=q) (conj ((1/2:ℂ)+I*t)) (-n) (neg_ne_zero.mpr hn) x/
          ψ.LFunction (2*conj ((1/2:ℂ)+I*t)))*
        conj (response (q:=q) (conj ((1/2:ℂ)+I*t)) (-m) (neg_ne_zero.mpr hm) y/
          ψ.LFunction (2*conj ((1/2:ℂ)+I*t)))*matrix χ ψ ψ x y) := by
  rw [AllCuspArithmeticGram.critical,contraction]

end DirichletWeylBound.AllCuspArithmeticScalarDiagonal
