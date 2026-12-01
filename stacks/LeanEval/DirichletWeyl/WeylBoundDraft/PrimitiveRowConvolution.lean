module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveRowSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimitiveRowConvolution
open Complex PrimitiveRowGCD PrimitiveRowSeries

/-- The genuine continued periodic L-function agrees with its positive-index series. -/
lemma LFunction_eq_pnat (q : ℕ+) (A : ZMod q → ℂ) {w : ℂ} (hw : 1 < w.re) :
    ZMod.LFunction A w=∑' c : ℕ+,A (c:ZMod q)*(c:ℂ)^(-w) := by
  rw [ZMod.LFunction_eq_LSeries A hw,LSeries]
  rw [←tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero (fun n=>A (n:ZMod q)) w)]
  apply tsum_congr
  intro c
  rw [LSeries.term_of_ne_zero c.ne_zero,cpow_neg,div_eq_mul_inv]

lemma summable_character_norm (q : ℕ+) (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k : ℕ+=>‖ψ (k:ZMod q)*(k:ℂ)^(-w)‖) := by
  have h := (ψ.LSeriesSummable_of_one_lt_re hw).norm.comp_injective
    (show Function.Injective (fun k : ℕ+=>(k:ℕ)) from Subtype.val_injective)
  refine h.congr fun k => ?_
  change ‖LSeries.term (fun n=>ψ (n:ZMod q)) w (k:ℕ)‖=‖ψ (k:ZMod q)*(k:ℂ)^(-w)‖
  rw [LSeries.term_of_ne_zero k.ne_zero,cpow_neg,div_eq_mul_inv]

lemma term_multiply (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (ψ : DirichletCharacter ℂ q)
    (hK : ∀ a c d : ZMod q,K (a*c) (a*d)=ψ a*K c d) (w : ℂ)
    (x : ℕ+ × Primitive q) :
    term q K w (multiply q x).1 (multiply q x).2.val=
      (ψ (x.1:ZMod q)*(x.1:ℂ)^(-w))*term q K w x.2.1 x.2.2.val.val := by
  rcases x with ⟨k,⟨c,d⟩⟩
  simp only [multiply,term,PNat.mul_coe,Nat.cast_mul]
  rw [hK,Complex.natCast_mul_natCast_cpow]
  ring

/-- Actual gcd convolution; every rearrangement is inside absolute convergence. -/
lemma LFunction_mul_primitive (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    (ψ : DirichletCharacter ℂ q)
    (hK : ∀ a c d : ZMod q,K (a*c) (a*d)=ψ a*K c d)
    {w : ℂ} (hw : 2 < w.re) :
    ψ.LFunction w*primitive q K w=full q K w := by
  rw [DirichletCharacter.LFunction,LFunction_eq_pnat q ψ (by linarith),primitive]
  rw [tsum_mul_tsum_of_summable_norm (summable_character_norm q ψ (by linarith))
    (summable_primitive_norm q K hw)]
  rw [full,←(equivalence q).tsum_eq (fun x=>term q K w x.1 x.2.val)]
  apply tsum_congr
  intro x
  exact (term_multiply q K ψ hK w x).symm

end DirichletWeylBound.PrimitiveRowConvolution
