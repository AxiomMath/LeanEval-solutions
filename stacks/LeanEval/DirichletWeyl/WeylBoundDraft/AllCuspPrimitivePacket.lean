module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveHeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketLeftCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspEpsteinSpan

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitivePacket
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open BinaryPrimitiveSigns AllCuspPrimitiveOrbits AllCuspPrimitiveHeight HyperbolicQuotient
open scoped MatrixGroups ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual original compact logarithmic height amplitude, including its half-density. -/
def amplitude (g : AllCuspComplexLogPackets.Test) (y : ℝ) : ℂ :=
  (Real.exp (Real.log y/2):ℂ)*g.val (Real.log y)

/-- Actual global primitive-row packet summand, with inverse original character. -/
def term (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) : ℂ :=
  conj (AllCuspBoundaryBasis.value χ j (BinaryPrimitiveMatrices.representative n))*
    amplitude g (height χ j (BinaryPrimitiveMatrices.representative n) z)

def signedTerm (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (c : BinaryPrimitiveSigns.Classes) : ℂ := term χ j g z (BinaryPrimitiveSigns.representative c)

lemma term_of_class (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (n m : BinaryLatticeGCD.Primitive) (he : classify n=classify m) : term χ j g z n=term χ j g z m := by
  have hc : classify (bottom (BinaryPrimitiveMatrices.representative n))=
      classify (bottom (BinaryPrimitiveMatrices.representative m)) := by simpa only [bottom_representative] using he
  rw [term,term,value_eq_of_class χ j _ _ hc,height_eq_of_class χ j _ _ hc]

lemma term_neg (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) : term χ j g z (neg n)=term χ j g z n := by
  apply term_of_class
  exact (classify_eq_iff _ _).mpr (Or.inr (neg_neg n).symm)

lemma signedTerm_class (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) : signedTerm χ j g z (classify n)=term χ j g z n := by
  apply term_of_class
  exact Quotient.out_eq _

lemma signedTerm_row (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (a : effectiveGamma0 q) : signedTerm χ j g z (row χ j a)=AllCuspPacketLeftCosets.uncut χ j g a z := by
  change conj (weight χ j (row χ j a))*
    amplitude g (height χ j (BinaryPrimitiveMatrices.representative (BinaryPrimitiveSigns.representative (row χ j a))) z)=_
  rw [weight_row,AllCuspPrimitiveOrbits.row,height_representative,←normalized_height]
  unfold amplitude AllCuspPacketLeftCosets.uncut
  rw [Complex.inv_eq_conj (EffectiveNebentypus.norm_character χ a)]
  ring

lemma signedTerm_embedding (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (c : AllCuspLeftCosets.Classes χ j) : signedTerm χ j g z (embedding χ j c)=
      AllCuspPacketLeftCosets.uncut χ j g (AllCuspLeftCosets.representative χ j c) z := by
  rw [←embedding_representative,signedTerm_row]

lemma signedTerm_support (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    Function.support (signedTerm χ j g z) ⊆ Set.range (embedding χ j) := by
  intro c hc
  apply mem_range_of_weight_ne_zero
  intro hz
  apply hc
  change conj (weight χ j c)*_=0
  rw [hz,map_zero,zero_mul]

lemma summable_cosets (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    Summable (fun c : AllCuspLeftCosets.Classes χ j=>
      AllCuspPacketLeftCosets.uncut χ j g (AllCuspLeftCosets.representative χ j c) z) := by
  have hs := (AllCuspPacketLeftCosets.summable_terms χ j g z).comp_injective
    (AllCuspLeftCosets.equivalence χ j).injective
  change Summable (fun p : AllCuspLeftCosets.Classes χ j×ℤ=>
    WeightedCompactPoincare.wterm (EffectiveNebentypus.character χ) (AllCuspComplexLogPackets.seed χ j g).val
      (AllCuspLeftCosets.equivalence χ j p) z) at hs
  exact hs.prod.congr (fun c=>AllCuspPacketLeftCosets.left_sum χ j g (AllCuspLeftCosets.representative χ j c) z)

lemma summable_signedTerm (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    Summable (signedTerm χ j g z) := by
  apply (embedding χ j).injective.summable_iff (fun c hc=>?_) |>.mp
  · exact (summable_cosets χ j g z).congr (fun c=>(signedTerm_embedding χ j g z c).symm)
  · by_contra hn
    exact hc (signedTerm_support χ j g z hn)

/-- Full original effective-group packet as a sum over its genuine supported signed primitive rows. -/
lemma series_eq_signed (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    AllCuspComplexSeries.series χ j g z=∑' c : BinaryPrimitiveSigns.Classes,signedTerm χ j g z c := by
  rw [AllCuspPacketLeftCosets.series_eq_cosets,←(embedding χ j).injective.tsum_eq (signedTerm_support χ j g z)]
  exact tsum_congr (fun c=>(signedTerm_embedding χ j g z c).symm)

lemma summable_term (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    Summable (term χ j g z) := by
  apply (BinaryPrimitiveSigns.equivalence.summable_iff).mp
  have hs := (summable_signedTerm χ j g z).norm.mul_norm (Summable.of_finite : Summable (fun _ : Bool=>‖(1:ℂ)‖))
  apply (hs.of_norm).congr
  rintro ⟨c,b⟩
  change signedTerm χ j g z c*1=term χ j g z (flatten (c,b))
  cases b <;> simp only [flatten,Bool.false_eq_true,ite_false,ite_true,mul_one,term_neg,signedTerm]

/-- Actual full effective-group packet equals half the sum over both signs of the primitive rows. -/
lemma series_eq_primitive_global (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    AllCuspComplexSeries.series χ j g z=(1/2:ℂ)*∑' n : BinaryLatticeGCD.Primitive,term χ j g z n := by
  rw [BinaryPrimitiveSigns.tsum_even _ (term_neg χ j g z) (summable_term χ j g z),series_eq_signed]
  change (∑' c : BinaryPrimitiveSigns.Classes,signedTerm χ j g z c)=
    (1/2:ℂ)*(2*∑' c : BinaryPrimitiveSigns.Classes,signedTerm χ j g z c)
  ring

/-- Literal cusp-coordinate primitive summand, retaining normalized height divided by width. -/
def cuspTerm (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) : ℂ :=
  conj (AllCuspFiniteRowKernel.rowKernel χ j j (n.val 1:ZMod q) (n.val 0:ZMod q))*
    amplitude g (height χ j (BinaryPrimitiveMatrices.representative n) ((RationalCuspAtlas.matrix j.val)⁻¹ • z))

lemma term_reindex (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) : term χ j g z n=(width χ j:ℂ)/(q:ℂ)*
      cuspTerm χ j g z (BinaryPrimitiveAction.act (RationalCuspAtlas.matrix j.val) n) := by
  rw [term,AllCuspEpsteinSpan.value_representative,map_mul,map_div₀]
  simp only [map_natCast]
  rw [cuspTerm,primitive_height_act,smul_inv_smul]
  ring

/-- Exact original packet-to-primitive formula: effective central multiplicity two, inverse
character, q, width, and the true cusp coordinates are all discharged. -/
lemma series_eq_primitive (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    AllCuspComplexSeries.series χ j g z=(width χ j:ℂ)/(2*(q:ℂ))*
      ∑' n : BinaryLatticeGCD.Primitive,cuspTerm χ j g z n := by
  rw [series_eq_primitive_global]
  simp_rw [term_reindex]
  rw [tsum_mul_left]
  conv_rhs => rw [←(BinaryPrimitiveAction.equivalence (RationalCuspAtlas.matrix j.val)).tsum_eq]
  change (1/2:ℂ)*((width χ j:ℂ)/(q:ℂ)*∑' n : BinaryLatticeGCD.Primitive,
    cuspTerm χ j g z (BinaryPrimitiveAction.act (RationalCuspAtlas.matrix j.val) n))=_
  dsimp only [BinaryPrimitiveAction.equivalence]
  ring_nf
  rfl

lemma summable_cuspTerm (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    Summable (cuspTerm χ j g z) := by
  have hw : (width χ j:ℂ)/(q:ℂ)≠0 := div_ne_zero
    (by exact_mod_cast (width χ j).ne_zero) (by exact_mod_cast NeZero.ne q)
  apply (BinaryPrimitiveAction.equivalence (RationalCuspAtlas.matrix j.val)).summable_iff.mp
  apply (summable_mul_left_iff hw).mp
  exact (summable_term χ j g z).congr (fun n=>term_reindex χ j g z n)

/-- The fully expanded original compact-log packet formula. -/
lemma series_formula (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (z : UpperHalfPlane) :
    AllCuspComplexSeries.series χ j g z=(width χ j:ℂ)/(2*(q:ℂ))*
      ∑' n : BinaryLatticeGCD.Primitive,
        conj (AllCuspFiniteRowKernel.rowKernel χ j j (n.val 1:ZMod q) (n.val 0:ZMod q))*
          (Real.exp (Real.log ((BinaryPrimitiveMatrices.representative n •
            ((RationalCuspAtlas.matrix j.val)⁻¹ • z)).im/(width χ j:ℝ))/2):ℂ)*
          g.val (Real.log ((BinaryPrimitiveMatrices.representative n •
            ((RationalCuspAtlas.matrix j.val)⁻¹ • z)).im/(width χ j:ℝ))) := by
  simpa only [cuspTerm,amplitude,height,mul_assoc] using series_eq_primitive χ j g z

end DirichletWeylBound.AllCuspPrimitivePacket
