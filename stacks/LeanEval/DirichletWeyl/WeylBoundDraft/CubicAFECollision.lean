module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFEIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.DiagonalWeightSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubicAFECollision
open Complex CubicAFEIndex
variable {q:ℕ}

/-- The literal collision indices retain the original coprimality restriction on d. -/
abbrev Index (q:ℕ) := {d:ℕ+ // d.val.Coprime q} × ℕ+ × ℕ+

def lift (p:Index q) : EisensteinAFE.CubicIndex q := (p.1,p.2.1*p.2.2,p.2.1,p.2.2)

lemma lift_injective : Function.Injective (lift (q:=q)) := by
  intro p r h
  exact congrArg (fun z:EisensteinAFE.CubicIndex q => (z.1,z.2.2)) h

lemma collision (p:Index q) : right (lift p)=left (lift p) := rfl

lemma mem_range (p:EisensteinAFE.CubicIndex q) : p∈Set.range (lift (q:=q)) ↔ right p=left p := by
  constructor
  · rintro ⟨r,rfl⟩
    exact collision r
  · intro hp
    refine ⟨(p.1,p.2.2),?_⟩
    exact Prod.ext rfl (Prod.ext (Subtype.ext hp.symm) rfl)

lemma denominator_lift (p:Index q) : denominator (lift p)=(p.1.val.val:ℝ)*(p.2.1.val:ℝ)*p.2.2.val := by
  rw [denominator_eq]
  have hr : (right (lift p):ℝ)=(p.2.1.val:ℝ)*p.2.2.val := by simp [right,lift]
  have hl : (left (lift p):ℝ)=(p.2.1.val:ℝ)*p.2.2.val := by simp [left,lift]
  rw [hr,hl,←pow_two,Real.sqrt_sq (by positivity)]
  simp only [lift]
  ring

lemma first_lift (p:Index q) : firstArgument (lift p)=(p.2.1.val:ℝ)*p.2.2.val/q := by
  simp [firstArgument,lift]

lemma second_lift (p:Index q) : secondArgument (lift p)=
    ((p.2.1.val:ℝ)*p.2.2.val*(p.1.val.val:ℝ)^2)/(q:ℝ)^2 := by
  simp only [secondArgument,lift,Nat.cast_mul,Nat.cast_pow]
  ring

/-- Injective inclusion into the unrestricted three-positive-integer majorant. -/
def natIndex (p:Index q) : ℕ×ℕ×ℕ := (p.1.val.natPred,p.2.1.natPred,p.2.2.natPred)

lemma natIndex_injective : Function.Injective (natIndex (q:=q)) := by
  intro p r h
  apply Prod.ext
  · apply Subtype.ext
    exact PNat.natPred_injective (congrArg Prod.fst h)
  · apply Prod.ext
    · exact PNat.natPred_injective (congrArg (fun z:ℕ×ℕ×ℕ => z.2.1) h)
    · exact PNat.natPred_injective (congrArg (fun z:ℕ×ℕ×ℕ => z.2.2) h)

lemma index_pred (n:ℕ+) : DiagonalWeightSum.index n.natPred=(n.val:ℝ) := by
  unfold DiagonalWeightSum.index
  exact_mod_cast PNat.natPred_add_one n

lemma term_eq (χ:DirichletCharacter ℂ q) (t:ℝ) (p:Index q) :
    (denominator (lift p))⁻¹*‖GL2AFEWeight.weight χ 1 t (firstArgument (lift p))‖*
      ‖GL2AFEWeight.weight χ 2 t (secondArgument (lift p))‖=DiagonalWeightSum.term χ t (natIndex p) := by
  simp only [denominator_lift,first_lift,second_lift,DiagonalWeightSum.term,natIndex,index_pred]

lemma summable_weight [NeZero q] (χ:DirichletCharacter ℂ q) (t:ℝ) :
    Summable (fun p:Index q => DiagonalWeightSum.term χ t (natIndex p)) :=
  (DiagonalWeightSum.summable_term χ t).comp_injective natIndex_injective

lemma tsum_weight_le [NeZero q] (χ:DirichletCharacter ℂ q) (t:ℝ) :
    (∑'p:Index q,DiagonalWeightSum.term χ t (natIndex p))≤DiagonalWeightSum.diagonalSum χ t :=
  tsum_comp_le_tsum_of_inj (DiagonalWeightSum.summable_term χ t)
    (DiagonalWeightSum.term_nonneg χ t) natIndex_injective

lemma summable_lift_iff {E:Type*} [NormedAddCommGroup E] (f:EisensteinAFE.CubicIndex q→E)
    (hf:∀p,right p≠left p → f p=0) : Summable (fun p:Index q=>f (lift p)) ↔ Summable f :=
  lift_injective.summable_iff (fun p hp=>hf p (fun h=>hp ((mem_range p).mpr h)))

lemma tsum_lift {E:Type*} [NormedAddCommGroup E] (f:EisensteinAFE.CubicIndex q→E)
    (hf:∀p,right p≠left p → f p=0) : (∑'p:Index q,f (lift p))=∑'p,f p := by
  apply lift_injective.tsum_eq
  intro p hp
  rw [mem_range]
  by_contra hn
  exact hp (hf p hn)

end DirichletWeylBound.CubicAFECollision
