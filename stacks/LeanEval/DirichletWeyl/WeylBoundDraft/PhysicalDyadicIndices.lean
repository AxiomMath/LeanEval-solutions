module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.PhysicalDyadicIndices

abbrev Scale := (ℕ × ℕ) × ℕ
abbrev Base := Scale × ℕ

def encode (p : Base) (k : Fin 3 → ℕ) : Fin 7 → ℕ :=
  ![p.1.1.1,p.1.1.2,p.1.2,k 0,k 1,k 2,p.2]

def zeroEncode (p : Base) : Fin 4 → ℕ := ![p.1.1.1,p.1.1.2,p.1.2,p.2]

lemma encode_injective : Function.Injective (fun z : Base × (Fin 3 → ℕ) => encode z.1 z.2) := by
  rintro ⟨⟨⟨⟨a,b⟩,c⟩,l⟩,k⟩ ⟨⟨⟨⟨a',b'⟩,c'⟩,l'⟩,k'⟩ h
  have hh (i : Fin 7) := congrFun h i
  have ha : a=a' := hh 0
  have hb : b=b' := hh 1
  have hc : c=c' := hh 2
  have hl : l=l' := hh 6
  have hk : k=k' := by ext i;fin_cases i <;> [exact hh 3;exact hh 4;exact hh 5]
  subst a';subst b';subst c';subst l';subst k';rfl

lemma zeroEncode_injective : Function.Injective zeroEncode := by
  rintro ⟨⟨⟨a,b⟩,c⟩,l⟩ ⟨⟨⟨a',b'⟩,c'⟩,l'⟩ h
  have hh (i : Fin 4) := congrFun h i
  have ha : a=a' := hh 0
  have hb : b=b' := hh 1
  have hc : c=c' := hh 2
  have hl : l=l' := hh 3
  subst a';subst b';subst c';subst l';rfl

noncomputable def blocks (N : ℕ) (S : Finset Base) : Finset (Fin 7 → ℕ) := by
  classical
  exact (S ×ˢ (Finset.univ : Finset (Fin 3 → Fin N))).image (fun z => encode z.1 (fun i => (z.2 i).val))

noncomputable def zeros (S : Finset Base) : Finset (Fin 4 → ℕ) := by
  classical
  exact S.image zeroEncode

lemma sum_blocks {A : Type*} [AddCommMonoid A] (N : ℕ) (S : Finset Base) (f : (Fin 7 → ℕ) → A) :
    (∑v∈blocks N S,f v)=∑p∈S,∑k : Fin 3 → Fin N,f (encode p (fun i => (k i).val)) := by
  classical
  rw [blocks,Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro x _ y _ h
    have hh := @encode_injective (x.1,fun i => (x.2 i).val) (y.1,fun i => (y.2 i).val) h
    apply Prod.ext
    · exact congrArg (fun z : Base × (Fin 3 → ℕ) => z.1) hh
    · funext i
      apply Fin.ext
      exact congrFun (congrArg (fun z : Base × (Fin 3 → ℕ) => z.2) hh) i

lemma sum_zeros {A : Type*} [AddCommMonoid A] (S : Finset Base) (f : (Fin 4 → ℕ) → A) :
    (∑v∈zeros S,f v)=∑p∈S,f (zeroEncode p) := by
  classical
  unfold zeros
  rw [Finset.sum_image]
  exact fun _ _ _ _ h => zeroEncode_injective h

end DirichletWeylBound.PhysicalDyadicIndices
