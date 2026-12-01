module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowParity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowFunctionalEquation
open Complex FiniteRowCharacterProjection PeriodicRowLFunction
open scoped FourierTransform

/-- The exact archimedean factor from the even periodic L-function equation. -/
def factor (q : ℕ+) (s : ℂ) : ℂ :=
  (q:ℂ)^(1-2*s)*(2*Real.pi:ℂ)^(-(2-2*s))*Gamma (2-2*s)*
    (exp (Real.pi*I*(2-2*s)/2)+exp (-Real.pi*I*(2-2*s)/2))

/-- The finite Fourier-transformed numerator, with the original denominator retained. -/
def transformed (q : ℕ+) (K : ZMod q→ZMod q→ℂ) (s : ℂ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ q,
    ZMod.LFunction (ZMod.dft (mass q (project q K ψ))) (2-2*s)/ψ.LFunction (2*s)

lemma even_LFunction (q : ℕ+) (Φ : ZMod q→ℂ) (hΦ : Function.Even Φ) (s : ℂ)
    (hs : ∀ n : ℕ,2-2*s≠-(n:ℂ)) (hs1 : 2-2*s≠1) :
    ZMod.LFunction Φ (2*s-1)=factor q s*ZMod.LFunction (ZMod.dft Φ) (2-2*s) := by
  have he : (fun x=>Φ (-x))=Φ := funext hΦ
  have h := ZMod.LFunction_one_sub Φ hs (Or.inr hs1)
  rw [he] at h
  convert h using 1
  · congr 1
    ring
  · unfold factor
    rw [show (2-2*s)-1=1-2*s by ring]
    ring

/-- Exact functional equation for the existing finite-row continued expression. -/
lemma continued_eq (q : ℕ+) (K : ZMod q→ZMod q→ℂ)
    (hK : ∀ c d,K (-c) (-d)=K c d) (s : ℂ)
    (hs : ∀ n : ℕ,2-2*s≠-(n:ℂ)) (hs1 : 2-2*s≠1) :
    FiniteRowContinuation.continued q K (2*s)=factor q s*transformed q K s := by
  unfold FiniteRowContinuation.continued transformed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [even_LFunction q _ (FiniteRowParity.projected_mass_even q K hK ψ) s hs hs1,mul_div_assoc]

lemma critical_nonexceptional {t : ℝ} (ht : t≠0) :
    (∀ n : ℕ,2-2*((1/2:ℂ)+I*t)≠-(n:ℂ)) ∧ 2-2*((1/2:ℂ)+I*t)≠1 := by
  constructor
  · intro n he
    have h := congrArg Complex.re he
    norm_num at h
    exact_mod_cast (show (1:ℝ)≠-(n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n]) h
  · intro he
    apply ht
    have h := congrArg Complex.im he
    norm_num at h
    linarith

end DirichletWeylBound.FiniteRowFunctionalEquation
