module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPlusTermScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestCommonSeedBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowTestGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowUniformTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowPlusTerm
open Real Complex MeasureTheory Set OriginalKLLowTest
open scoped ComplexConjugate

/-- The literal transformed original modulus summand. The actual Gram coefficient retains
its Fourier-forced order and conjugation; the level modulus is exactly q*r. -/
def term (T : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ) (r : ℕ+) : ℂ :=
  PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r /
    ((Real.pi:ℂ)*((q*r.val:ℕ):ℂ))*
      PlusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t:ℂ))
        (4*Real.pi*Real.sqrt ((n:ℝ)*m)/((q*r.val:ℕ):ℝ))

/-- Exact U/J specialization at X=sqrt(n*m)/(q*r), including all pi and scaling factors. -/
theorem term_eq (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) (r : ℕ+) :
    OriginalGramModulusLimit.term χ n m (seed T) (seed T) r=term T χ n m r :=
  OriginalPlusTermScaling.term_eq (seed T) (seed T)
    (PlusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)))
    (fun X hX => LowTestCommonSeedBesselIdentity.plus_transform T hT hX) χ n m hn hm r

/-- The unchanged literal coefficient is the conjugate of the original ordered twisted sum. -/
lemma coefficient_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ) (r : ℕ+) :
    PoincareGram.gramCoefficient χ (n:ℤ) (m:ℤ) r=
      conj (KloostermanPoisson.twistedKloosterman (r:=r.val) χ
        ((n:ℤ):ZMod (q*r.val)) ((m:ℤ):ZMod (q*r.val))) := rfl

/-- Absolute convergence of the actual transformed series over every positive modulus. -/
theorem summable_norm (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    Summable (fun r:ℕ+ => ‖term T χ n m r‖) := by
  simpa only [term_eq T hT χ n m hn hm] using
    OriginalLowTestGeometry.summable_norm T hT χ n m hn hm

/-- Uniform reciprocal-square control for the literal plus-transform summand. -/
theorem norm_bound : ∃ K : ℝ,0<K ∧ ∀T : ℝ,1≤T →
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ),0<n → 0<m → ∀r:ℕ+,
      ‖term T χ n m r‖≤K*T^10*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2 := by
  obtain ⟨K,hK,hb⟩ := OriginalLowUniformKernel.norm_term
  refine ⟨K,hK,?_⟩
  intro T hT q _ χ n m hn hm r
  simpa only [term_eq T (zero_lt_one.trans_le hT) χ n m hn hm] using hb T hT χ n m hn hm r

/-- Genuine transformed-series tail with the original level factor and full positive-modulus range. -/
theorem tail_bound : ∃C : ℝ,0<C ∧ ∀T : ℝ,1≤T →
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ),0<n → 0<m →
    ∀R : ℝ,0<R →
      Summable (fun r:ℕ+ => ‖PNatReciprocalTail.tail R (term T χ n m) r‖) ∧
      (∑'r:ℕ+,‖PNatReciprocalTail.tail R (term T χ n m) r‖)≤
        C*T^10*((n:ℝ)*m)/(q:ℝ)^2*R^(-(1/2:ℝ)) ∧
      ‖(∑'r:ℕ+,term T χ n m r)-(∑'r:ℕ+,if (r:ℝ)≤R then term T χ n m r else 0)‖≤
        C*T^10*((n:ℝ)*m)/(q:ℝ)^2*R^(-(1/2:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := OriginalLowUniformTail.bound
  refine ⟨C,hC,?_⟩
  intro T hT q _ χ n m hn hm R hR
  have he : OriginalGramModulusLimit.term χ n m (seed T) (seed T)=term T χ n m :=
    funext (term_eq T (zero_lt_one.trans_le hT) χ n m hn hm)
  simpa only [he] using hb T hT χ n m hn hm R hR

end DirichletWeylBound.OriginalLowPlusTerm
