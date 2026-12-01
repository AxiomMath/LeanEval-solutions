module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourierBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNormalizedContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspThetaConnection
open Classical Complex UpperHalfPlane AllCuspLogPackets AllCuspCellCode
open AllCuspBinaryEpstein AllCuspFiniteRowKernel AllCuspGlobalCoefficient AllCuspFourierBoundary
open BinaryThetaInversion BinaryEpsteinGCDCoefficient AllCuspRegularizedSpan
open FiniteRowCharacterProjection PeriodicRowLFunction
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine finite Fourier/Gamma/L connection coefficient before cusp-height normalization. -/
def rawEntry (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (q:ℂ)⁻¹*arch q s*((width χ i:ℂ)/(q:ℂ)) *
    ∑ ψ : DirichletCharacter ℂ q,
      ZMod.LFunction (N:=q) (ZMod.dft (N:=q) (mass ⟨q,NeZero.pos q⟩
        (project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ))) (2*s)/
          BinaryPrimitiveContinuation.denominator q ψ (1-s)

/-- The exact finite functional equation of the original unprojected primitive theta columns. -/
lemma row_functional_equation (j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hs1 : s≠1) :
    AllCuspPrimitiveContinuation.row χ j j ((RationalCuspAtlas.matrix j.val)⁻¹ • z) (1-s)=
      ∑ i : SingularCusp χ,rawEntry χ i j s*
        AllCuspPrimitiveContinuation.row χ i i ((RationalCuspAtlas.matrix i.val)⁻¹ • z) s := by
  conv_lhs => unfold AllCuspPrimitiveContinuation.row BinaryPrimitiveContinuation.continued
  change (∑ ψ : DirichletCharacter ℂ q,AllCuspBinaryEpstein.completed χ j j ψ
    ((RationalCuspAtlas.matrix j.val)⁻¹ • z) (1-s)/BinaryPrimitiveContinuation.denominator q ψ (1-s))=_
  simp_rw [functional_equation_span χ j _ z hs hsHalf hs1]
  unfold span rawEntry
  simp_rw [periodic_cusp]
  simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro ψ _
  ring

/-- The incoming-normalized actual raw theta column, in the inverse spatial character convention. -/
def rawColumn (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  AllCuspNormalizedContinuation.factor χ j s*
    AllCuspPrimitiveContinuation.row χ j j ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s

lemma factor_ne_zero (j : SingularCusp χ) (s : ℂ) : AllCuspNormalizedContinuation.factor χ j s≠0 := by
  have hw : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  exact mul_ne_zero (div_ne_zero hw (mul_ne_zero (by norm_num) hq))
    (Complex.cpow_ne_zero_iff.mpr (.inl hw))

/-- The actual connection coefficient with both true incoming cusp normalizations restored. -/
def entry (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  AllCuspNormalizedContinuation.factor χ j (1-s)/AllCuspNormalizedContinuation.factor χ i s*rawEntry χ i j s

lemma normalized_functional_equation (j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hs1 : s≠1) :
    rawColumn χ j z (1-s)=∑ i : SingularCusp χ,entry χ i j s*rawColumn χ i z s := by
  unfold rawColumn
  rw [row_functional_equation χ j z hs hsHalf hs1,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold entry
  field_simp [factor_ne_zero χ i s]

end DirichletWeylBound.AllCuspThetaConnection
