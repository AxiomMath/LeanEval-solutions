module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDoubleCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLeftCosets
open Classical AllCuspLogPackets AllCuspStabilizer AllCuspDoubleCosets HyperbolicQuotient
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def act (j : SingularCusp χ) (a : effectiveGamma0 q) (n : ℤ) : effectiveGamma0 q :=
  translation χ j n*a

lemma act_zero (j : SingularCusp χ) (a : effectiveGamma0 q) : act χ j a 0=a := by
  simp only [act,translation_zero,one_mul]

lemma act_add (j : SingularCusp χ) (a : effectiveGamma0 q) (n m : ℤ) :
    act χ j (act χ j a n) m=act χ j a (n+m) := by
  simp only [act,translation_add]
  rw [←mul_assoc,translation_comm]

lemma act_injective (j : SingularCusp χ) (a : effectiveGamma0 q) : Function.Injective (act χ j a) := by
  intro n m h
  exact translation_injective χ j (mul_right_cancel h)

/-- Actual effective left-cusp-stabilizer equivalence; the central sign is already removed. -/
def relation (j : SingularCusp χ) : Setoid (effectiveGamma0 q) where
  r a b := ∃ n : ℤ,act χ j a n=b
  iseqv := {
    refl := fun a=>⟨0,act_zero χ j a⟩
    symm := by
      rintro a b ⟨n,rfl⟩
      exact ⟨-n,by rw [act_add,add_neg_cancel,act_zero]⟩
    trans := by
      rintro a b c ⟨n,rfl⟩ ⟨m,rfl⟩
      exact ⟨n+m,(act_add χ j a n m).symm⟩ }

def Classes (j : SingularCusp χ) := Quotient (relation χ j)

def representative (j : SingularCusp χ) (c : Classes χ j) : effectiveGamma0 q := Quotient.out c

def flatten (j : SingularCusp χ) (v : Classes χ j×ℤ) : effectiveGamma0 q := act χ j (representative χ j v.1) v.2

lemma class_flatten (j : SingularCusp χ) (v : Classes χ j×ℤ) :
    Quotient.mk (relation χ j) (flatten χ j v)=v.1 := by
  have h : Quotient.mk (relation χ j) (representative χ j v.1)=
      Quotient.mk (relation χ j) (flatten χ j v) := Quotient.sound ⟨v.2,rfl⟩
  exact h.symm.trans (Quotient.out_eq v.1)

lemma flatten_bijective (j : SingularCusp χ) : Function.Bijective (flatten χ j) := by
  constructor
  · rintro ⟨c,n⟩ ⟨d,m⟩ h
    have he : c=d := (class_flatten χ j (c,n)).symm.trans
      ((congrArg (Quotient.mk (relation χ j)) h).trans (class_flatten χ j (d,m)))
    subst d
    exact Prod.ext rfl (act_injective χ j (representative χ j c) h)
  · intro a
    let c : Classes χ j := Quotient.mk (relation χ j) a
    have h : relation χ j (representative χ j c) a := Quotient.exact (Quotient.out_eq c)
    obtain ⟨n,hn⟩ := h
    exact ⟨(c,n),hn⟩

/-- The full original effective group is exactly the disjoint union of its true cusp cosets times
all normalized integral translations. -/
def equivalence (j : SingularCusp χ) : (Classes χ j×ℤ)≃effectiveGamma0 q :=
  Equiv.ofBijective (flatten χ j) (flatten_bijective χ j)

end DirichletWeylBound.AllCuspLeftCosets
