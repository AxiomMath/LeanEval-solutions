module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveMatrices
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaModular
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveContinuation
open Complex UpperHalfPlane BinaryLatticeGCD BinaryPrimitiveMatrices MultidimensionalPoisson
variable (q : ℕ) [NeZero q]

/-- The actual primitive-height series, retaining both central signs. -/
def heightSeries (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' n : Primitive,A (residues 2 q n.val)*((representative n • z).im:ℂ)^s

/-- The full scalar relating normalized theta Mellin continuation and primitive heights. -/
def denominator (ψ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (Real.pi:ℂ)^(-s)*Gamma s*ψ.LFunction (2*s)*(q:ℂ)^s

lemma q_cpow_ne_zero (s : ℂ) : (q:ℂ)^s≠0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact_mod_cast NeZero.ne q

lemma summable_height (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : Primitive=>A (residues 2 q n.val)*((representative n • z).im:ℂ)^s) := by
  apply (summable_mul_left_iff (q_cpow_ne_zero q s)).mp
  have h := (BinaryEpsteinPrimitive.summable_primitive_norm q A z hs).of_norm
  simpa only [term_eq_height] using h

lemma denominator_ne_zero (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) : denominator q ψ s≠0 := by
  have hw1 : 2*s≠1 := by
    intro he
    apply hsHalf
    calc s=(2*s)/2 := by ring
         _=1/2 := by rw [he]
  have hw : 1≤(2*s).re := by simp;linarith
  unfold denominator
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Gamma_ne_zero_of_re_pos (by linarith)))
    (ψ.LFunction_ne_zero_of_one_le_re (.inr hw1) hw)) (q_cpow_ne_zero q s)

lemma analyticAt_denominator (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0<s.re) (hsHalf : s≠1/2) : AnalyticAt ℂ (denominator q ψ) s := by
  have hp : AnalyticAt ℂ (fun s : ℂ=>(Real.pi:ℂ)^(-s)) s :=
    (differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt s
  have hq : AnalyticAt ℂ (fun s : ℂ=>(q:ℂ)^s) s :=
    (differentiable_id.const_cpow (Or.inl (by exact_mod_cast NeZero.ne q))).analyticAt s
  have hw1 : 2*s≠1 := by
    intro he
    apply hsHalf
    calc s=(2*s)/2 := by ring
         _=1/2 := by rw [he]
  have hL := (FiniteRowContinuationRegularity.analyticAt_periodic ⟨q,NeZero.pos q⟩ ψ hw1).comp
    (f:=fun s : ℂ=>2*s) (analyticAt_const.mul analyticAt_id)
  exact ((hp.mul (AllCuspScatteringRegularity.analyticAt_Gamma_region (.inl hs))).mul hL).mul hq

/-- Genuine continuation of each projected primitive-height series, with its exact scalar removed. -/
def continued (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) : ℂ :=
  BinaryEpsteinContinuation.completed q A z s/denominator q ψ s

lemma continued_eq_height (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q)
    (hA : ∀ (k : ℕ+) (n : Fin 2→ℤ),A (residues 2 q (fun l=>(k:ℤ)*n l))=
      ψ (k:ZMod q)*A (residues 2 q n)) (z : ℍ) {s : ℂ} (hs : 1<s.re) :
    continued q A ψ z s=heightSeries q A z s := by
  have hd := denominator_ne_zero q ψ (s:=s) (by linarith) (by
    intro he;rw [he] at hs;norm_num at hs)
  unfold continued
  apply (div_eq_iff hd).mpr
  rw [BinaryEpsteinPrimitive.completed_eq q A ψ hA z hs,primitive_eq_height]
  unfold denominator heightSeries
  ring

lemma analyticAt_continued (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q) (z : ℍ)
    {s : ℂ} (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hsOne : s≠1) :
    AnalyticAt ℂ (continued q A ψ z) s := by
  have hs0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  exact (BinaryEpsteinContinuation.analyticAt_completed q A z hs0 hsOne).div
    (analyticAt_denominator q ψ (by linarith) hsHalf) (denominator_ne_zero q ψ hs hsHalf)

end DirichletWeylBound.BinaryPrimitiveContinuation
