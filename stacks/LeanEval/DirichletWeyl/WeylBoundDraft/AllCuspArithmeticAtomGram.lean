module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspArithmeticScalarDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspArithmeticAtomGram
open Classical Complex AllCuspResidueGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal signed-divisor response of an inducing row with its genuine scalar L denominator. -/
def channel (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (s : ℂ) (n : ℤ) (hn : n≠0) : ℂ :=
  BoundaryDivisorCoefficient.linearMap q s n hn K/ψ.LFunction (2*s)

lemma channel_coordinates (ψ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (s : ℂ) (n : ℤ) (hn : n≠0) :
    channel ψ K s n hn=∑ x : ZMod q×ZMod q,
      K x*(response (q:=q) s n hn x/ψ.LFunction (2*s)) := by
  rw [channel,divisor_coordinates,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Substitute an exact equal-sector atom matrix in the original arithmetic Gram.
All signs and totalized actual L denominators are unchanged. -/
lemma contraction_of_matrix
    (α : DirichletCharacter ℂ q→Type*) [∀ ψ,Fintype (α ψ)]
    (A : ∀ ψ,α ψ→ZMod q×ZMod q→ℂ) (w : ∀ ψ,α ψ→ℂ)
    (hM : ∀ ψ x y,matrix χ ψ ψ x y=
      ∑ a : α ψ,w ψ a*A ψ a x*conj (A ψ a y))
    (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    AllCuspArithmeticGram.arithmetic χ s n m hn hm=
      ∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,w ψ a*
        channel ψ (A ψ a) (conj s) (-n) (neg_ne_zero.mpr hn)*
        conj (channel ψ (A ψ a) (conj s) (-m) (neg_ne_zero.mpr hm)) := by
  rw [AllCuspArithmeticScalarDiagonal.contraction]
  apply Finset.sum_congr rfl
  intro ψ _
  simp only [hM,Finset.mul_sum]
  calc
    _=∑ a : α ψ,∑ y : ZMod q×ZMod q,∑ x : ZMod q×ZMod q,
      (response (q:=q) (conj s) (-n) (neg_ne_zero.mpr hn) x/ψ.LFunction (2*conj s))*
      conj (response (q:=q) (conj s) (-m) (neg_ne_zero.mpr hm) y/ψ.LFunction (2*conj s))*
      (w ψ a*A ψ a x*conj (A ψ a y)) := by
        calc
          _=∑ y : ZMod q×ZMod q,∑ a : α ψ,∑ x : ZMod q×ZMod q,
            (response (q:=q) (conj s) (-n) (neg_ne_zero.mpr hn) x/ψ.LFunction (2*conj s))*
            conj (response (q:=q) (conj s) (-m) (neg_ne_zero.mpr hm) y/ψ.LFunction (2*conj s))*
            (w ψ a*A ψ a x*conj (A ψ a y)) := by
              apply Finset.sum_congr rfl
              intro y _
              exact Finset.sum_comm
          _=_ := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [channel_coordinates,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Exact normalized atom contraction of the original critical amplitude Gram. -/
lemma amplitude_of_matrix
    (α : DirichletCharacter ℂ q→Type*) [∀ ψ,Fintype (α ψ)]
    (A : ∀ ψ,α ψ→ZMod q×ZMod q→ℂ) (nA : ∀ ψ,α ψ→ℝ)
    (hM : ∀ ψ x y,matrix χ ψ ψ x y=
      ∑ a : α ψ,((q:ℂ)^2*(Nat.totient q:ℂ)/(nA ψ a:ℂ))*A ψ a x*conj (A ψ a y))
    (t : ℝ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) n m hn hm=
      (Real.cosh (Real.pi*t):ℂ)*conj (AllCuspArithmeticGram.mode t n)*
        AllCuspArithmeticGram.mode t m*
      (∑ ψ : DirichletCharacter ℂ q,∑ a : α ψ,((Nat.totient q:ℂ)/(nA ψ a:ℂ))*
        channel ψ (A ψ a) (conj ((1/2:ℂ)+I*t)) (-n) (neg_ne_zero.mpr hn)*
        conj (channel ψ (A ψ a) (conj ((1/2:ℂ)+I*t)) (-m) (neg_ne_zero.mpr hm))) := by
  rw [AllCuspArithmeticGram.critical,contraction_of_matrix χ α A
    (fun ψ a=>(q:ℂ)^2*(Nat.totient q:ℂ)/(nA ψ a:ℂ)) hM]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  apply Finset.sum_congr rfl
  intro a _
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  field_simp

end DirichletWeylBound.AllCuspArithmeticAtomGram
