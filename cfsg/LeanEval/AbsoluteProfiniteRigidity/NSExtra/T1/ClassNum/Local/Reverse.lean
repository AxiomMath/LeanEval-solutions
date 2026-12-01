module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local.Adjoint

/-!
# Reciprocal polynomials and `g⁻¹` (step D2)

Blueprint node: step D2 (local lemma `exists_twoGen_nondeg`) of `BLUEPRINT-ClassNumber.md`, used in
the paired case (`Local/Paired.lean`), where the adjoint of `f(g)` is `(σ f)(g⁻¹)` and one must
rewrite polynomials in `g⁻¹` as polynomials in `g`.

Main result: `aeval_symm_eq`, the reciprocal-polynomial identity
`q(g⁻¹) = (reverse q)(g) · g⁻ᵈ` with `d = natDegree q`, valid in `End V` for any invertible `g`
on a finite-dimensional space (the computation takes place in the commutative algebra `F[g]`).

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963) for the overall scheme (see
`BLUEPRINT-ClassNumber.md`); the class-number bound is an input to Nikolov–Segal,
Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

open Polynomial

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Reciprocal polynomial identity for `g⁻¹`: `q(g⁻¹) = (reverse q)(g) · g⁻ᵈ`. -/
theorem aeval_symm_eq [FiniteDimensional F V] (g : V ≃ₗ[F] V) (q : F[X]) :
    aeval (g.symm : Module.End F V) q =
      aeval (g : Module.End F V) q.reverse * (g.symm : Module.End F V) ^ q.natDegree := by
  letI : CommRing (adjA g) :=
    { (inferInstance : Ring (adjA g)) with
      mul_comm := fun a b => Std.Commutative.comm (op := (· * ·)) a b }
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
