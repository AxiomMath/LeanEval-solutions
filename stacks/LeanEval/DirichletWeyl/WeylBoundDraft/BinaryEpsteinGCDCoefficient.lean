module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicBoundaryFunction
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinGCDCoefficient
open Complex UpperHalfPlane BinaryEpsteinTerms BinaryPrimitiveMatrices BinaryLatticeGCD
open BinaryGaussianCoordinates BinaryEpsteinSummability MultidimensionalPoisson BinaryResidueAction
variable (q : ℕ) [NeZero q]

/-- The original bounded-coordinate weight, read on the actual residue ring. -/
def ringCoefficient (A : (Fin 2→Fin q)→ℂ) (v : Fin 2→ZMod q) : ℂ := A ((residuesEquiv q).symm v)

lemma ringCoefficient_residues (A : (Fin 2→Fin q)→ℂ) (n : Fin 2→ℤ) :
    ringCoefficient q A (fun l=>(n l:ZMod q))=A (residues 2 q n) := by
  rw [ringCoefficient,←residuesEquiv_residues,Equiv.symm_apply_apply]

lemma ringCoefficient_scaled_bottom (A : (Fin 2→Fin q)→ℂ) (k : ℕ+) (n : Primitive) :
    ringCoefficient q A (PeriodicBoundaryFunction.scalar (k:ZMod q)
      (PeriodicBoundaryFunction.bottom (q:=q) (representative n)))=
      A (residues 2 q (fun l=>(k:ℤ)*n.val l)) := by
  rw [←ringCoefficient_residues q A (fun l=>(k:ℤ)*n.val l)]
  congr 1
  funext l
  fin_cases l <;> simp [PeriodicBoundaryFunction.scalar,PeriodicBoundaryFunction.bottom,representative]

lemma term_scale_value (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) (k : ℕ+) (n : Fin 2→ℤ) :
    term q A z s (fun l=>(k:ℤ)*n l)=
      (k:ℂ)^(-(2*s))*A (residues 2 q (fun l=>(k:ℤ)*n l))/
        ((quadratic z (latticePoint 2 1 n)/(q:ℝ):ℝ):ℂ)^s := by
  unfold term
  rw [quadratic_scale,mul_div_assoc ((k:ℝ)^2),Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (div_nonneg (quadratic_nonneg z n) (Nat.cast_nonneg q)),
    Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [←Complex.natCast_cpow_natCast_mul (k:ℕ) 2 s]
  simp only [Nat.cast_ofNat,Complex.cpow_neg]
  ring

lemma term_primitive_scale (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) (k : ℕ+) (n : Primitive) :
    term q A z s (fun l=>(k:ℤ)*n.val l)=
      (q:ℂ)^s*(A (residues 2 q (fun l=>(k:ℤ)*n.val l))*(k:ℂ)^(-(2*s))*
        ((representative n • z).im:ℂ)^s) := by
  rw [term_scale_value]
  have he := term_eq_height q (fun _=>A (residues 2 q (fun l=>(k:ℤ)*n.val l))) z s n
  unfold term at he
  calc
    _=(k:ℂ)^(-(2*s))*(A (residues 2 q (fun l=>(k:ℤ)*n.val l))/
        ((quadratic z (latticePoint 2 1 n.val)/(q:ℝ):ℝ):ℂ)^s) := by ring
    _=_ := by rw [he];ring

lemma series_eq_iterated_gcd (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinMellin.series q A z s=
      ∑' n : Primitive,∑' k : ℕ+,term q A z s (fun l=>(k:ℤ)*n.val l) := by
  have hs0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  have ht : Summable (fun v : ℕ+×Primitive=>term q A z s (multiply v).val) :=
    (BinaryEpsteinTerms.summable_norm q A z hs).of_norm.comp_injective
      (Subtype.val_injective.comp multiply_injective)
  rw [series_eq_nonzero q A z hs0,←BinaryLatticeGCD.equivalence.tsum_eq]
  change (∑' v : ℕ+×Primitive,term q A z s (multiply v).val)=_
  calc
    _ = ∑' v : Primitive×ℕ+,term q A z s (multiply (v.2,v.1)).val :=
      ((Equiv.prodComm Primitive ℕ+).tsum_eq (fun v : ℕ+×Primitive=>term q A z s (multiply v).val)).symm
    _ = _ := ht.prod_symm.tsum_prod

lemma sum_gcd_terms (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) (n : Primitive) :
    (∑' k : ℕ+,term q A z s (fun l=>(k:ℤ)*n.val l))=
      (q:ℂ)^s*(PeriodicBoundaryFunction.value (ringCoefficient q A) s (representative n)*
        ((representative n • z).im:ℂ)^s) := by
  have hs2 : 1<(2*s).re := by simp;linarith
  simp only [term_primitive_scale,tsum_mul_left,tsum_mul_right]
  congr 2
  unfold PeriodicBoundaryFunction.value
  calc
    _ = ∑' k : ℕ+,ringCoefficient q A (PeriodicBoundaryFunction.scalar (k:ZMod q)
        (PeriodicBoundaryFunction.bottom (q:=q) (representative n)))*(k:ℂ)^(-(2*s)) := by
      apply tsum_congr
      intro k
      rw [ringCoefficient_scaled_bottom]
    _ = _ := (PrimitiveRowConvolution.LFunction_eq_pnat ⟨q,NeZero.pos q⟩
      (fun d=>ringCoefficient q A (PeriodicBoundaryFunction.scalar d
        (PeriodicBoundaryFunction.bottom (q:=q) (representative n)))) hs2).symm

/-- The actual full lattice gcd decomposition with arbitrary finite coefficients: the inner positive
gcd sum is its genuine continued periodic L-function on the sharp convergent half-plane. -/
lemma series_eq_gcd_coefficient (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinMellin.series q A z s=(q:ℂ)^s*
      ∑' n : Primitive,PeriodicBoundaryFunction.value (ringCoefficient q A) s (representative n)*
        ((representative n • z).im:ℂ)^s := by
  rw [series_eq_iterated_gcd q A z hs]
  simp only [sum_gcd_terms q A z hs,tsum_mul_left]

lemma completed_eq_gcd_coefficient (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    BinaryEpsteinContinuation.completed q A z s=(Real.pi:ℂ)^(-s)*Gamma s*(q:ℂ)^s*
      ∑' n : Primitive,PeriodicBoundaryFunction.value (ringCoefficient q A) s (representative n)*
        ((representative n • z).im:ℂ)^s := by
  rw [BinaryEpsteinMellin.completed_eq_series q A z hs,series_eq_gcd_coefficient q A z hs]
  ring

end DirichletWeylBound.BinaryEpsteinGCDCoefficient
