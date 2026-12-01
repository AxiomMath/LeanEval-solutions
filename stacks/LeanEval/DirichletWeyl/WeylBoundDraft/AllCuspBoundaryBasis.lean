module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBoundaryDetermination
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspReferenceChange
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLeadingRow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBoundaryBasis
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open AllCuspFiniteRowKernel AllCuspFiniteWeightAction CuspBoundaryDetermination
open FiniteTopRowAction KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual original finite row kernel as a function of an integral matrix, normalized by its
proved incoming top-row multiplicity. -/
def value (j : SingularCusp χ) (g : SL(2,ℤ)) : ℂ :=
  (width χ j:ℂ)/(q:ℂ)*rowKernel χ j j ((g*RationalCuspAtlas.matrix j.val) 1 0:ZMod q)
    ((g*RationalCuspAtlas.matrix j.val) 1 1:ZMod q)

lemma value_translate (j : SingularCusp χ) (n : ℤ) (g : SL(2,ℤ)) :
    value χ j (translation n*g)=value χ j g := by
  have he (h : SL(2,ℤ)) (k : Fin 2) : (translation n*h) 1 k=h 1 k := by
    rw [BinaryPrimitiveAction.mul_entry]
    simp [translation]
  simp only [value,mul_assoc,he]

lemma value_neg (j : SingularCusp χ) (g : SL(2,ℤ)) : value χ j (-g)=value χ j g := by
  unfold value
  rw [neg_mul]
  have hn (h : SL(2,ℤ)) (i k : Fin 2) : (-h) i k= -(h i k) := rfl
  simp only [hn,Int.cast_neg,AllCuspFiniteRowParity.row_even]

lemma value_right (j : SingularCusp χ) (g : SL(2,ℤ)) (γ : CongruenceSubgroup.Gamma0 q) :
    value χ j (g*γ.val)=value χ j g*nebentypus χ γ := by
  have he : g*γ.val*RationalCuspAtlas.matrix j.val=
      (g*RationalCuspAtlas.matrix j.val)*cuspRight χ j γ := by unfold cuspRight;group
  have hk := AllCuspFiniteWeightAction.rowKernel_right χ j j γ
    ((g*RationalCuspAtlas.matrix j.val) 1 0:ZMod q) ((g*RationalCuspAtlas.matrix j.val) 1 1:ZMod q)
  have hrow (h a : SL(2,ℤ)) (k : Fin 2) : ((h*a) 1 k:ZMod q)=
      (h 1 0:ZMod q)*(a 0 k:ZMod q)+(h 1 1:ZMod q)*(a 1 k:ZMod q) := by
    rw [BinaryPrimitiveAction.mul_entry,Int.cast_add,Int.cast_mul,Int.cast_mul]
  unfold value
  rw [he,hrow (g*RationalCuspAtlas.matrix j.val) (cuspRight χ j γ) 0,
    hrow (g*RationalCuspAtlas.matrix j.val) (cuspRight χ j γ) 1]
  change _=_*_
  rw [show rowKernel χ j j
      (((g*RationalCuspAtlas.matrix j.val) 1 0:ZMod q)*(cuspRight χ j γ 0 0:ZMod q)+
        ((g*RationalCuspAtlas.matrix j.val) 1 1:ZMod q)*(cuspRight χ j γ 1 0:ZMod q))
      (((g*RationalCuspAtlas.matrix j.val) 1 0:ZMod q)*(cuspRight χ j γ 0 1:ZMod q)+
        ((g*RationalCuspAtlas.matrix j.val) 1 1:ZMod q)*(cuspRight χ j γ 1 1:ZMod q))=
      rowKernel χ j j ((g*RationalCuspAtlas.matrix j.val) 1 0:ZMod q)
        ((g*RationalCuspAtlas.matrix j.val) 1 1:ZMod q)*(χ⁻¹ (γ.val 1 1:ZMod q))^2 from hk]
  rw [nebentypus_apply]
  ring

/-- Every basis element is an actual arithmetic boundary function, with all covariance proved. -/
def data (j : SingularCusp χ) : Data χ where
  toFun := value χ j
  translate := value_translate χ j
  neg := value_neg χ j
  right := value_right χ j

lemma value_cusp (j k : SingularCusp χ) : value χ j (RationalCuspAtlas.matrix k.val)⁻¹=
    if k=j then 1 else 0 := by
  have he := AllCuspReferenceChange.rowKernel_right χ j j k (0:ZMod q) 1
  have hb (g : SL(2,ℤ)) : rowMul (reduce q g) ((0:ZMod q),1)=((g 1 0:ZMod q),(g 1 1:ZMod q)) := by
    simp [rowMul,reduce_entry]
  rw [hb] at he
  change rowKernel χ j j (((RationalCuspAtlas.matrix k.val)⁻¹*RationalCuspAtlas.matrix j.val) 1 0:ZMod q)
      (((RationalCuspAtlas.matrix k.val)⁻¹*RationalCuspAtlas.matrix j.val) 1 1:ZMod q)=rowKernel χ k j 0 1 at he
  unfold value
  rw [he]
  have h := AllCuspLeadingRow.rowKernel_zero_one χ k j
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  by_cases hkj : k=j
  · subst k
    rw [ite_eq_left rfl] at h ⊢
    rw [div_mul_eq_mul_div,h,div_self hq]
  · have hw : (width χ k:ℂ)≠0 := by exact_mod_cast (width χ k).ne_zero
    rw [ite_eq_right hkj] at h ⊢
    rw [(mul_eq_zero.mp h).resolve_left hw,mul_zero]

/-- The genuine finite singular-cusp expansion of arbitrary prescribed boundary values. -/
def combination (a : SingularCusp χ→ℂ) : Data χ where
  toFun g := ∑ j,a j*value χ j g
  translate n g := by simp only [value_translate]
  neg g := by simp only [value_neg]
  right g γ := by simp only [value_right,mul_assoc,Finset.sum_mul]

/-- Exact finite basis expansion on every integral matrix; nonsingular cusps vanish by their true
stabilizer character, not by an extra support assumption. -/
lemma expansion (F : Data χ) (g : SL(2,ℤ)) :
    F.toFun g=∑ j : SingularCusp χ,F.toFun (RationalCuspAtlas.matrix j.val)⁻¹*value χ j g := by
  have he : F.toFun=(combination χ (fun j=>F.toFun (RationalCuspAtlas.matrix j.val)⁻¹)).toFun := by
    apply CuspBoundaryDetermination.ext χ
    intro k hk
    let k' : SingularCusp χ := ⟨k,hk⟩
    change F.toFun (RationalCuspAtlas.matrix k'.val)⁻¹=
      ∑ j : SingularCusp χ,F.toFun (RationalCuspAtlas.matrix j.val)⁻¹*value χ j (RationalCuspAtlas.matrix k'.val)⁻¹
    simp only [value_cusp]
    simp
  exact congrFun he g

end DirichletWeylBound.AllCuspBoundaryBasis
