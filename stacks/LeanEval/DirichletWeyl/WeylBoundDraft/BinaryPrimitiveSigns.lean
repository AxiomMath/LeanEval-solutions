module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveSigns
open Classical Complex Matrix Matrix.SpecialLinearGroup BinaryLatticeGCD
open scoped MatrixGroups

def neg (n : Primitive) : Primitive := ⟨-n.val,by
  have h := Int.isCoprime_iff_gcd_eq_one.mpr n.property
  exact Int.isCoprime_iff_gcd_eq_one.mp h.neg_left.neg_right⟩

lemma neg_neg (n : Primitive) : neg (neg n)=n := by apply Subtype.ext;exact _root_.neg_neg n.val

lemma neg_ne_self (n : Primitive) : neg n≠n := by
  intro h
  apply primitive_ne_zero n
  funext k
  have hk := congrArg (fun n : Primitive=>n.val k) h
  change -n.val k=n.val k at hk
  change n.val k=0
  omega

def relation : Setoid Primitive where
  r n m := m=n ∨ m=neg n
  iseqv := {
    refl := fun n=>Or.inl rfl
    symm := by
      rintro n m (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (neg_neg n).symm
    trans := by
      rintro n m k (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg n) }

def Classes := Quotient relation

def classify (n : Primitive) : Classes := Quotient.mk relation n

def representative (c : Classes) : Primitive := Quotient.out c

def flatten (v : Classes×Bool) : Primitive := if v.2 then neg (representative v.1) else representative v.1

lemma class_flatten (v : Classes×Bool) : classify (flatten v)=v.1 := by
  have h : classify (representative v.1)=v.1 := Quotient.out_eq v.1
  cases hb : v.2
  · simpa only [flatten,hb,Bool.false_eq_true,ite_false] using h
  · have hn : classify (neg (representative v.1))=classify (representative v.1) :=
      (Quotient.sound (Or.inr rfl : relation (representative v.1) (neg (representative v.1)))).symm
    simpa only [flatten,hb,ite_true] using hn.trans h

lemma flatten_bijective : Function.Bijective flatten := by
  constructor
  · rintro ⟨c,b⟩ ⟨d,e⟩ h
    have he : c=d := (class_flatten (c,b)).symm.trans ((congrArg classify h).trans (class_flatten (d,e)))
    subst d
    cases b <;> cases e
    · rfl
    · exact False.elim (neg_ne_self (representative c) h.symm)
    · exact False.elim (neg_ne_self (representative c) h)
    · rfl
  · intro n
    have h : relation (representative (classify n)) n := Quotient.exact (Quotient.out_eq (classify n))
    rcases h with h | h
    · exact ⟨(classify n,false),h.symm⟩
    · exact ⟨(classify n,true),h.symm⟩

/-- Exact two-to-one central-sign decomposition of all actual primitive integer rows. -/
def equivalence : (Classes×Bool)≃Primitive := Equiv.ofBijective flatten flatten_bijective

lemma tsum_even (f : Primitive→ℂ) (hf : ∀ n,f (neg n)=f n) (hs : Summable f) :
    (∑' n : Primitive,f n)=2*∑' c : Classes,f (representative c) := by
  rw [←equivalence.tsum_eq]
  have h := hs.comp_injective equivalence.injective
  change Summable (fun v : Classes×Bool=>f (flatten v)) at h
  change (∑' v : Classes×Bool,f (flatten v))=_
  rw [h.tsum_prod]
  simp only [tsum_fintype,Fintype.sum_bool,flatten,ite_true,Bool.false_eq_true,ite_false,hf]
  rw [←tsum_mul_left]
  exact tsum_congr (fun c=>by ring)

/-- The actual primitive bottom row of an integral determinant-one matrix, in (d,c) order. -/
def bottom (g : SL(2,ℤ)) : Primitive :=
  ⟨![g 1 1,g 1 0],Int.isCoprime_iff_gcd_eq_one.mp (g.isCoprime_row 1).symm⟩

lemma bottom_representative (n : Primitive) : bottom (BinaryPrimitiveMatrices.representative n)=n := by
  apply Subtype.ext
  funext k
  fin_cases k <;> rfl

lemma bottom_neg (g : SL(2,ℤ)) : bottom (-g)=neg (bottom g) := by
  apply Subtype.ext
  funext k
  fin_cases k <;> rfl

lemma bottom_translation (n : ℤ) (g : SL(2,ℤ)) : bottom (KloostermanCosets.translation n*g)=bottom g := by
  have h := PoincareSeries.left_translation_row g n
  apply Subtype.ext
  funext k
  fin_cases k
  · exact congrFun h 1
  · exact congrFun h 0

lemma classify_eq_iff (n m : Primitive) : classify n=classify m ↔ m=n ∨ m=neg n := Quotient.eq

/-- Integral matrices determine the same signed primitive row exactly when they differ by a
signed left translation. -/
lemma bottom_class_eq_iff (g h : SL(2,ℤ)) : classify (bottom g)=classify (bottom h) ↔
    ∃ n : ℤ,h=KloostermanCosets.translation n*g ∨ h= -(KloostermanCosets.translation n*g) := by
  rw [classify_eq_iff]
  constructor
  · intro hr
    have hzero : (h*g⁻¹) 1 0=0 := by
      change (h.val*g.val.adjugate) 1 0=0
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
      rcases hr with hr | hr
      · have hc := congrArg (fun n : Primitive=>n.val 1) hr
        have hd := congrArg (fun n : Primitive=>n.val 0) hr
        change h 1 0=g 1 0 at hc
        change h 1 1=g 1 1 at hd
        rw [hc,hd]
        ring
      · have hc := congrArg (fun n : Primitive=>n.val 1) hr
        have hd := congrArg (fun n : Primitive=>n.val 0) hr
        change h 1 0= -g 1 0 at hc
        change h 1 1= -g 1 1 at hd
        rw [hc,hd]
        ring
    obtain ⟨n,hn | hn⟩ := (CuspStabilizer.triangular_iff (h*g⁻¹)).mp hzero
    · exact ⟨n,Or.inl (by simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun a=>a*g) hn)⟩
    · exact ⟨n,Or.inr (by simpa only [mul_assoc,inv_mul_cancel,mul_one,neg_mul] using congrArg (fun a=>a*g) hn)⟩
  · rintro ⟨n,rfl | rfl⟩
    · exact Or.inl (bottom_translation n g)
    · exact Or.inr (by rw [bottom_neg,bottom_translation])

lemma bottom_class_neg (g : SL(2,ℤ)) : classify (bottom (-g))=classify (bottom g) := by
  exact (classify_eq_iff _ _).mpr (Or.inr (by rw [bottom_neg,neg_neg]))

lemma bottom_class_translation (n : ℤ) (g : SL(2,ℤ)) :
    classify (bottom (KloostermanCosets.translation n*g))=classify (bottom g) := by rw [bottom_translation]

end DirichletWeylBound.BinaryPrimitiveSigns
