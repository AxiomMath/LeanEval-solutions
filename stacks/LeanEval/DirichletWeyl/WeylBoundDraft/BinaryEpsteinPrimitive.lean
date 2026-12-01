module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveRowConvolution

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinPrimitive
open Complex UpperHalfPlane BinaryEpsteinTerms BinaryLatticeGCD

variable (q : ℕ) [NeZero q]

/-- The actual primitive binary lattice series, retaining both central signs. -/
def primitive (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' n : BinaryLatticeGCD.Primitive,term q A z s n.val

lemma summable_primitive_norm (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : BinaryLatticeGCD.Primitive=>‖term q A z s n.val‖) :=
  (summable_norm q A z hs).comp_injective Subtype.val_injective

/-- True gcd decomposition of the absolutely convergent full binary series. -/
lemma LFunction_mul_primitive (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q)
    (hA : ∀ (k : ℕ+) (n : Fin 2→ℤ),A (MultidimensionalPoisson.residues 2 q (fun i=>(k:ℤ)*n i))=
      ψ (k:ZMod q)*A (MultidimensionalPoisson.residues 2 q n))
    (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    ψ.LFunction (2*s)*primitive q A z s=BinaryEpsteinMellin.series q A z s := by
  have hs2 : 1<(2*s).re := by norm_num;linarith
  have hs0 : s≠0 := by intro h;rw [h,zero_re] at hs;linarith
  have hL : ψ.LFunction (2*s)=∑' k : ℕ+,ψ (k:ZMod q)*(k:ℂ)^(-(2*s)) :=
    PrimitiveRowConvolution.LFunction_eq_pnat ⟨q,NeZero.pos q⟩ ψ hs2
  have hchar : Summable (fun k : ℕ+=>‖ψ (k:ZMod q)*(k:ℂ)^(-(2*s))‖) :=
    PrimitiveRowConvolution.summable_character_norm ⟨q,NeZero.pos q⟩ ψ hs2
  rw [hL,primitive,tsum_mul_tsum_of_summable_norm hchar (summable_primitive_norm q A z hs),
    series_eq_nonzero q A z hs0,←BinaryLatticeGCD.equivalence.tsum_eq]
  apply tsum_congr
  intro v
  exact (term_scale q A ψ hA z s v.1 v.2.val).symm

/-- The genuine completed primitive-row identity with all Gamma and level factors visible. -/
lemma completed_eq (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q)
    (hA : ∀ (k : ℕ+) (n : Fin 2→ℤ),A (MultidimensionalPoisson.residues 2 q (fun i=>(k:ℤ)*n i))=
      ψ (k:ZMod q)*A (MultidimensionalPoisson.residues 2 q n))
    (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinContinuation.completed q A z s=
      (Real.pi:ℂ)^(-s)*Complex.Gamma s*ψ.LFunction (2*s)*primitive q A z s := by
  rw [BinaryEpsteinMellin.completed_eq_series q A z hs,←LFunction_mul_primitive q A ψ hA z hs]
  ring

end DirichletWeylBound.BinaryEpsteinPrimitive
