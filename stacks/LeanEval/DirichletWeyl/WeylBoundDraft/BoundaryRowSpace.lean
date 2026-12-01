module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Pi

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryRowSpace

/-- Exact finite boundary laws, including all residue scalars rather than only units. -/
def space {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    Submodule ℂ (ZMod q × ZMod q → ℂ) where
  carrier := {K |
    (∀ c d b, K (c,c*b+d)=K (c,d)) ∧
    (∀ (u : (ZMod q)ˣ) c d,
      K (((u⁻¹ : (ZMod q)ˣ) : ZMod q)*c,(u : ZMod q)*d)=
        K (c,d)*((χ⁻¹)^2) (u : ZMod q)) ∧
    (∀ a c d, K (a*c,a*d)=ψ a*K (c,d))}
  zero_mem' := by simp
  add_mem' := by
    intro K L hK hL
    rcases hK with ⟨hKU,hKD,hKS⟩
    rcases hL with ⟨hLU,hLD,hLS⟩
    refine ⟨?_,?_,?_⟩
    · intro c d b; simp only [Pi.add_apply,hKU,hLU]
    · intro u c d; simp only [Pi.add_apply,hKD,hLD,add_mul]
    · intro a c d; simp only [Pi.add_apply,hKS,hLS,mul_add]
  smul_mem' := by
    intro z K hK
    rcases hK with ⟨hKU,hKD,hKS⟩
    refine ⟨?_,?_,?_⟩
    · intro c d b; simp only [Pi.smul_apply,smul_eq_mul,hKU]
    · intro u c d; simp only [Pi.smul_apply,smul_eq_mul,hKD,mul_assoc]
    · intro a c d; simp only [Pi.smul_apply,smul_eq_mul,hKS,mul_left_comm]

end DirichletWeylBound.BoundaryRowSpace
