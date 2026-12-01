module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedAFETrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalDistinctSeedOpposite
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowMinusKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPlusTermScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.NoncompactMinusPoincare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedAFEGeometry
open Complex MeasureTheory Set CubicAFEIndex OriginalWeightedAFETrace OriginalReflectionParity
open scoped ComplexConjugate
variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original character twist is retained also at nonunits. -/
def twist (p : EisensteinAFE.CubicIndex q) : ℂ := χ (left p:ZMod q)*conj (χ (right p:ZMod q))

/-- Actual mixed-seed diagonal, which is generally complex. -/
def diagonal (p : EisensteinAFE.CubicIndex q) : ℂ :=
  if right p=left p then ∫y in Ioi (0:ℝ),MixedSeedDiagonal.kernel
    (OriginalKLAFEWeightedLow.seed T χ 1 (firstArgument p))
    (OriginalKLAFEWeightedLow.seed T χ 2 (secondArgument p)) y else 0

/-- The genuine test keeps both arithmetic-dependent weights inside the spectral transform. -/
def test (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  SpectralTest.lowTest T (t:ℂ)*GL2AFEWeight.weight χ 1 t (firstArgument p)*
    GL2AFEWeight.weight χ 2 t (secondArgument p)

/-- Literal same-sign transformed modulus term: the exact coefficient order is unchanged. -/
def plusTerm (p : EisensteinAFE.CubicIndex q) (r : ℕ+) : ℂ :=
  PoincareGram.gramCoefficient χ (right p:ℤ) (left p:ℤ) r/
    ((Real.pi:ℂ)*((q*r.val:ℕ):ℂ))*PlusBesselTransform.transform (test T χ p)
      (4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/((q*r.val:ℕ):ℝ))

/-- Literal opposite-sign transformed modulus term, including the factor two. -/
def minusTerm (p : EisensteinAFE.CubicIndex q) (r : ℕ+) : ℂ :=
  2*PoincareGram.gramCoefficient χ (right p:ℤ) (-(left p:ℤ)) r/
    ((Real.pi:ℂ)*((q*r.val:ℕ):ℂ))*MinusBesselTransform.transform (test T χ p)
      (4*Real.pi*Real.sqrt ((right p:ℝ)*left p)/((q*r.val:ℕ):ℝ))

/-- Full true geometric expression for one arithmetic index, before dividing by its AFE denominator. -/
def geometry (p : EisensteinAFE.CubicIndex q) : ℂ :=
  twist χ p*(diagonal T χ p+(∑'r:ℕ+,plusTerm T χ p r)+(∑'r:ℕ+,minusTerm T χ p r))/2

include hT
lemma plus_eq (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    OriginalGramModulusLimit.term χ (right p) (left p)
      (OriginalKLAFEWeightedLow.seed T χ 1 (firstArgument p))
      (OriginalKLAFEWeightedLow.seed T χ 2 (secondArgument p)) r=plusTerm T χ p r :=
  OriginalPlusTermScaling.term_eq _ _ _
    (fun _ hX => AFEWeightedLowPlusKernel.plus_transform T hT χ 1 2 (by norm_num) (by norm_num)
      (firstArgument p) (secondArgument p) (firstArgument_pos p) (secondArgument_pos p) hX)
    χ (right p) (left p) (right_pos p) (left_pos p) r

lemma minus_eq (p : EisensteinAFE.CubicIndex q) (r : ℕ+) :
    OriginalOppositeModulusLimit.term χ (right p) (left p)
      (OriginalKLAFEWeightedLow.seed T χ 1 (firstArgument p))
      (OriginalKLAFEWeightedLow.seed T χ 2 (secondArgument p)) r=minusTerm T χ p r :=
  NoncompactMinusPoincare.term_eq _ _ _
    (fun _ hX => AFEWeightedLowMinusKernel.minus_transform T hT χ 1 2 (by norm_num) (by norm_num)
      (firstArgument p) (secondArgument p) (firstArgument_pos p) (secondArgument_pos p) hX)
    χ (right p) (left p) (right_pos p) (left_pos p) r

lemma summable_plus (p : EisensteinAFE.CubicIndex q) : Summable (fun r:ℕ+ => ‖plusTerm T χ p r‖) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ 2 (by norm_num)
    (secondArgument p) (secondArgument_pos p)
  have H := OriginalGramModulusLimit.summable_norm
    (OriginalKLAFEWeightedLow.profile T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalKLAFEWeightedLow.profile T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    (OriginalWeightedAFEVector.moment T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    hC hb (right p) (left p) (right_pos p) (left_pos p) χ
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p),
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p),
    plus_eq T hT χ p] using H

lemma summable_minus (p : EisensteinAFE.CubicIndex q) : Summable (fun r:ℕ+ => ‖minusTerm T χ p r‖) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ 2 (by norm_num)
    (secondArgument p) (secondArgument_pos p)
  have H := OriginalOppositeModulusLimit.summable_norm
    (OriginalKLAFEWeightedLow.profile T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalKLAFEWeightedLow.profile T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    (OriginalWeightedAFEVector.moment T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    hb (right p) (left p) (right_pos p) (left_pos p) χ
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p),
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p),
    minus_eq T hT χ p] using H

/-- Exact same-sign actual inner product, with mixed diagonal and full absolutely convergent PLUS series. -/
lemma same_inner (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (leftVector T hT χ p) (rightVector T hT χ p)=
      twist χ p*(diagonal T χ p+∑'r:ℕ+,plusTerm T χ p r) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ 1 (by norm_num)
    (firstArgument p) (firstArgument_pos p)
  obtain ⟨D,hD,hd⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ 2 (by norm_num)
    (secondArgument p) (secondArgument_pos p)
  have H := OriginalDistinctSeedGram.inner_eq
    (OriginalKLAFEWeightedLow.profile T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalKLAFEWeightedLow.profile T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    (SchwartzMap.continuous _) (SchwartzMap.continuous _)
    (OriginalWeightedAFEVector.moment T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalWeightedAFEVector.moment T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    hC hD hb hd
    (OriginalWeightedAFEVector.energy T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalWeightedAFEVector.energy T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    χ (right p) (left p) (right_pos p) (left_pos p)
  unfold leftVector rightVector OriginalWeightedAFEVector.vector OriginalProfileCoefficients.vector
  rw [inner_smul_left,inner_smul_right,H]
  simp only [OriginalDistinctSeedGram.gram,←OriginalKLAFEWeightedLow.seed_eq T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p),
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p),
    plus_eq T hT χ p,starRingEnd_self_apply,twist,diagonal,mul_assoc]

/-- Exact reflected actual inner product, preserving the signed coefficient and full MINUS series. -/
lemma opposite_inner (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (leftVector T hT χ p) (OriginalReflection.operator χ (rightVector T hT χ p))=
      twist χ p*(∑'r:ℕ+,minusTerm T χ p r) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ 1 (by norm_num)
    (firstArgument p) (firstArgument_pos p)
  obtain ⟨D,hD,hd⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ 2 (by norm_num)
    (secondArgument p) (secondArgument_pos p)
  have H := OriginalDistinctSeedOpposite.inner_eq
    (OriginalKLAFEWeightedLow.profile T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalKLAFEWeightedLow.profile T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    (SchwartzMap.continuous _) (SchwartzMap.continuous _)
    (OriginalWeightedAFEVector.moment T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalWeightedAFEVector.moment T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    hC hD hb hd
    (OriginalWeightedAFEVector.energy T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p))
    (OriginalWeightedAFEVector.energy T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p))
    χ (right p) (left p) (right_pos p) (left_pos p)
  unfold leftVector rightVector OriginalWeightedAFEVector.vector OriginalProfileCoefficients.vector
  rw [map_smul,inner_smul_left,inner_smul_right,H]
  simp only [←OriginalKLAFEWeightedLow.seed_eq T hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p),
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p),
    minus_eq T hT χ p,starRingEnd_self_apply,twist,mul_assoc]

/-- Actual even pairing for one arithmetic index: no Gram of a summed arithmetic family is taken. -/
theorem half_inner (p : EisensteinAFE.CubicIndex q) :
    (inner ℂ (leftVector T hT χ p) (rightVector T hT χ p)+
      inner ℂ (leftVector T hT χ p) (OriginalReflection.operator χ (rightVector T hT χ p)))/2=
      geometry T χ p := by
  rw [same_inner T hT χ p,opposite_inner T hT χ p]
  unfold geometry
  ring

omit hT [NeZero q] in
/-- Collisions retain the actual norm of the character, so nonunits are not silently removed. -/
lemma twist_collision (p : EisensteinAFE.CubicIndex q) (hp : right p=left p) :
    twist χ p=(‖χ (right p:ZMod q)‖^2:ℝ) := by
  rw [twist,←hp,Complex.mul_conj']
  norm_cast

end DirichletWeylBound.WeightedAFEGeometry
