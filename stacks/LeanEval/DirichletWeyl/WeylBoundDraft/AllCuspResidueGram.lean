module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspArithmeticGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidueGram
open Classical Complex AllCuspLogPackets AllCuspCellCode AllCuspColumnArithmeticNormalization
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal original global finite row, in divisor-coordinate order. -/
def row (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (x : ZMod q × ZMod q) : ℂ :=
  BinaryEpsteinGCDCoefficient.ringCoefficient q
    (AllCuspGlobalCoefficient.globalCoefficient χ j ψ) ![x.2,x.1]

/-- The finite matrix whose normalization is needed; no diagonalization is presumed. -/
def matrix (ψ φ : DirichletCharacter ℂ q) (x y : ZMod q × ZMod q) : ℂ :=
  ∑ j : SingularCusp χ, (width χ j:ℂ)*row χ j ψ x*conj (row χ j φ y)

/-- Coordinate response of the actual signed divisor functional. -/
def response (s : ℂ) (n : ℤ) (hn : n≠0) (x : ZMod q × ZMod q) : ℂ :=
  BoundaryDivisorCoefficient.linearMap q s n hn (Pi.single x 1)

lemma divisor_coordinates (s : ℂ) (n : ℤ) (hn : n≠0) (K : ZMod q × ZMod q→ℂ) :
    BoundaryDivisorCoefficient.linearMap q s n hn K=
      ∑ x : ZMod q × ZMod q, K x*response (q:=q) s n hn x := by
  have he : K=∑ x : ZMod q × ZMod q, K x • Pi.single x (1:ℂ) := by
    ext y
    simp [Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,response]

/-- Every coordinate response is still the original signed divisor/finite Fourier sum. -/
lemma response_explicit (s : ℂ) (n : ℤ) (hn : n≠0) (x : ZMod q × ZMod q) :
    response (q:=q) s n hn x=
      ∑ c ∈ BinaryThetaDivisorCoefficients.divisors (n*(q:ℤ))
        (mul_ne_zero hn (by exact_mod_cast NeZero.ne q)),
        (↑|c|:ℂ)^(1-2*s)*((q:ℂ)⁻¹*
          ∑ d : ZMod q, (Pi.single x (1:ℂ) : ZMod q × ZMod q→ℂ) ((c:ZMod q),d)*
            ZMod.stdAddChar (-((-(n*(q:ℤ)/c):ZMod q)*d))) := rfl

lemma arithmetic_coordinates (j : SingularCusp χ) (s : ℂ) (n : ℤ) (hn : n≠0) :
    arithmeticSum χ j s n hn=
      ∑ ψ : DirichletCharacter ℂ q, ∑ x : ZMod q × ZMod q,
        row χ j ψ x*(response (q:=q) s n hn x/ψ.LFunction (2*s)) := by
  unfold arithmeticSum
  apply Finset.sum_congr rfl
  intro ψ _
  change BoundaryDivisorCoefficient.linearMap q s n hn (row χ j ψ)/_= _
  rw [divisor_coordinates,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Fully finite contraction with the original width-weighted cusp matrix. -/
lemma contraction (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    AllCuspArithmeticGram.arithmetic χ s n m hn hm=
      ∑ φ : DirichletCharacter ℂ q, ∑ y : ZMod q × ZMod q,
      ∑ ψ : DirichletCharacter ℂ q, ∑ x : ZMod q × ZMod q,
        (response (q:=q) (conj s) (-n) (neg_ne_zero.mpr hn) x/ψ.LFunction (2*conj s))*
        conj (response (q:=q) (conj s) (-m) (neg_ne_zero.mpr hm) y/φ.LFunction (2*conj s))*
        matrix χ ψ φ x y := by
  simp only [AllCuspArithmeticGram.arithmetic,arithmetic_coordinates,map_sum,map_mul,
    Finset.mul_sum,Finset.sum_mul,matrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact original amplitude Gram as a finite contraction; all four frequency signs are allowed. -/
lemma amplitude_contraction (t : ℝ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) n m hn hm=
      ((Real.cosh (Real.pi*t):ℂ)/(q:ℂ)^2)*
      conj (AllCuspArithmeticGram.mode t n)*AllCuspArithmeticGram.mode t m*
      (∑ φ : DirichletCharacter ℂ q, ∑ y : ZMod q × ZMod q,
       ∑ ψ : DirichletCharacter ℂ q, ∑ x : ZMod q × ZMod q,
        (response (q:=q) (conj ((1/2:ℂ)+I*t)) (-n) (neg_ne_zero.mpr hn) x/
          ψ.LFunction (2*conj ((1/2:ℂ)+I*t)))*
        conj (response (q:=q) (conj ((1/2:ℂ)+I*t)) (-m) (neg_ne_zero.mpr hm) y/
          φ.LFunction (2*conj ((1/2:ℂ)+I*t)))*matrix χ ψ φ x y) := by
  rw [AllCuspArithmeticGram.critical,contraction]

end DirichletWeylBound.AllCuspResidueGram
