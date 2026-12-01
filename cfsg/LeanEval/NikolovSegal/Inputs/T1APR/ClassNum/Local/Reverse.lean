module

public import LeanEval.NikolovSegal.Inputs.T1APR.ClassNum.Local.Adjoint

@[expose] public section

open Polynomial

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

open scoped IsMulCommutative in
/-- Reciprocal polynomial identity for `g⁻¹`: `q(g⁻¹) = (reverse q)(g) · g⁻ᵈ`. -/
theorem aeval_symm_eq [FiniteDimensional F V] (g : V ≃ₗ[F] V) (q : F[X]) :
    aeval (g.symm : Module.End F V) q =
      aeval (g : Module.End F V) q.reverse * (g.symm : Module.End F V) ^ q.natDegree := by
  letI : CommRing (adjA g) :=
    haveI := Algebra.isMulCommutative_adjoin F (s := {(g : Module.End F V)}) (by simp)
    inferInstance
  let x : adjA g := ⟨(g.symm : Module.End F V), Gi_mem_adjA g⟩
  let y : adjA g := ⟨(g : Module.End F V), G_mem_adjA g⟩
  have hxy : x * y = 1 := Subtype.ext (by ext v; simp [x, y])
  have hyx : y * x = 1 := Subtype.ext (by ext v; simp [x, y])
  letI : Invertible x := ⟨y, hyx, hxy⟩
  have h : aeval (⅟x) q.reverse * x ^ q.natDegree = aeval x q :=
    Polynomial.eval₂_reverse_mul_pow (algebraMap F (adjA g)) x q
  have hinv : ⅟x = y := rfl
  rw [hinv] at h
  have h2 := congrArg (fun z : adjA g => (z : Module.End F V)) h
  have e1 : ∀ (p : F[X]) (z : adjA g),
      ((aeval z p : adjA g) : Module.End F V) = aeval (z : Module.End F V) p := fun p z =>
    (Polynomial.aeval_algHom_apply (adjA g).val z p).symm
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, e1] at h2
  exact h2.symm

end NikolovSegal.KeyThm.T1.ClassNum
