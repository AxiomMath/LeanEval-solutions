module
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Logic.Equiv.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckeActionConjugacy
variable {G H X : Type*} [SMul G X] [SMul H X]

/-- A semiconjugacy through an equivalence is injective when the source action is faithful. -/
lemma injective (f : X ≃ X) (c : G → H)
    (hG : ∀ {g k : G}, (∀ x : X, g • x=k • x) → g=k)
    (hc : ∀ g x, f (g • x)=c g • f x) : Function.Injective c := by
  intro g k he
  apply hG
  intro x
  apply f.injective
  rw [hc,hc,he]

/-- Actual inverse semiconjugacy witnesses give surjectivity under a faithful target action. -/
lemma surjective (f : X ≃ X) (c : G → H)
    (hH : ∀ {h k : H}, (∀ x : X, h • x=k • x) → h=k)
    (hc : ∀ g x, f (g • x)=c g • f x)
    (hb : ∀ h : H, ∃ g : G, ∀ x : X, f.symm (h • x)=g • f.symm x) :
    Function.Surjective c := by
  intro h
  obtain ⟨g,hg⟩ := hb h
  refine ⟨g,hH ?_⟩
  intro x
  have he := congrArg f (hg x)
  rw [Equiv.apply_symm_apply,hc,Equiv.apply_symm_apply] at he
  exact he.symm

end DirichletWeylBound.HeckeActionConjugacy
