module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Pi

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryRowSpan

/-- An exact two-row expansion lies in every submodule containing its two rows. -/
theorem two {ι : Type*} (S : Submodule ℂ (ι → ℂ)) {K A B : ι → ℂ}
    (hA : A ∈ S) (hB : B ∈ S) (a b : ℂ)
    (hK : ∀ i, K i = A i * a + B i * b) : K ∈ S := by
  have he : K = a • A + b • B := by
    funext i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hK i
  rw [he]
  exact S.add_mem (S.smul_mem a hA) (S.smul_mem b hB)

/-- An exact three-row expansion retains all three independently generated terms. -/
theorem three {ι : Type*} (S : Submodule ℂ (ι → ℂ)) {K A B C : ι → ℂ}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (a b c : ℂ)
    (hK : ∀ i, K i = A i * a + B i * b + C i * c) : K ∈ S := by
  have he : K = a • A + b • B + c • C := by
    funext i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hK i
  rw [he]
  exact S.add_mem (S.add_mem (S.smul_mem a hA) (S.smul_mem b hB)) (S.smul_mem c hC)

end DirichletWeylBound.BoundaryRowSpan
