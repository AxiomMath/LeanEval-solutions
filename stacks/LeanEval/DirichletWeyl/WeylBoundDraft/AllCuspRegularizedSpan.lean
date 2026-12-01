module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspEpsteinSpan
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinRegularized

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspRegularizedSpan
open Classical Complex UpperHalfPlane Set Filter Topology AllCuspLogPackets AllCuspCellCode
open AllCuspBinaryEpstein BinaryEpsteinGCDCoefficient
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The exact common scalar in the full lattice primitive-height decomposition. -/
def arch (q : ℕ) (s : ℂ) : ℂ := (Real.pi:ℂ)^(-s)*Gamma s*(q:ℂ)^s

/-- The pole-one regularized actual primitive continuation. -/
def regularizedRow (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ q,BinaryEpsteinRegularized.regularized q (coefficient χ i j ψ) z s/
    BinaryPrimitiveContinuation.denominator q ψ s

lemma regularizedRow_eq (i j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : s≠1) :
    regularizedRow χ i j z s=(s-1)*AllCuspPrimitiveContinuation.row χ i j z s := by
  unfold regularizedRow AllCuspPrimitiveContinuation.row BinaryPrimitiveContinuation.continued
  simp only [BinaryEpsteinRegularized.regularized_eq q _ z hs,mul_div_assoc,Finset.mul_sum]

/-- The actual finite cusp span, with continued primitive rows and periodic L-coefficients. -/
def span (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  arch q s*∑ j : SingularCusp χ,
    PeriodicBoundaryFunction.value (ringCoefficient q A) s (RationalCuspAtlas.matrix j.val)⁻¹*
      ((width χ j:ℂ)/(q:ℂ)*AllCuspPrimitiveContinuation.row χ j j
        ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s)

def regularizedSpan (A : (Fin 2→Fin q)→ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  arch q s*∑ j : SingularCusp χ,
    PeriodicBoundaryFunction.value (ringCoefficient q A) s (RationalCuspAtlas.matrix j.val)⁻¹*
      ((width χ j:ℂ)/(q:ℂ)*regularizedRow χ j j ((RationalCuspAtlas.matrix j.val)⁻¹ • z) s)

lemma regularizedSpan_eq (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ} (hs : s≠1) :
    regularizedSpan χ A z s=(s-1)*span χ A z s := by
  unfold regularizedSpan span
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [regularizedRow_eq χ j j _ hs]
  ring

lemma analyticAt_arch {s : ℂ} (hs : 0<s.re) : AnalyticAt ℂ (arch q) s := by
  have hp : AnalyticAt ℂ (fun s : ℂ=>(Real.pi:ℂ)^(-s)) s :=
    (differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt s
  have hq : AnalyticAt ℂ (fun s : ℂ=>(q:ℂ)^s) s :=
    (differentiable_id.const_cpow (Or.inl (by exact_mod_cast NeZero.ne q))).analyticAt s
  exact (hp.mul (AllCuspScatteringRegularity.analyticAt_Gamma_region (.inl hs))).mul hq

lemma analyticAt_regularizedRow (i j : SingularCusp χ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) : AnalyticAt ℂ (regularizedRow χ i j z) s := by
  have hs0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  apply Finset.analyticAt_fun_sum
  intro ψ _
  exact (BinaryEpsteinRegularized.analyticAt_regularized q _ z hs0).div
    (BinaryPrimitiveContinuation.analyticAt_denominator q ψ (by linarith) hsHalf)
    (BinaryPrimitiveContinuation.denominator_ne_zero q ψ hs hsHalf)

lemma analyticAt_periodic_value (A : (Fin 2→Fin q)→ℂ) (g : KloostermanCosets.SL2) {s : ℂ}
    (hsHalf : s≠1/2) : AnalyticAt ℂ (fun s=>PeriodicBoundaryFunction.value (ringCoefficient q A) s g) s := by
  have hw1 : 2*s≠1 := by
    intro he
    apply hsHalf
    calc s=(2*s)/2 := by ring
         _=1/2 := by rw [he]
  exact (FiniteRowContinuationRegularity.analyticAt_periodic ⟨q,NeZero.pos q⟩
    (fun d=>ringCoefficient q A (PeriodicBoundaryFunction.scalar d (PeriodicBoundaryFunction.bottom g))) hw1).comp
      (f:=fun s : ℂ=>2*s) (analyticAt_const.mul analyticAt_id)

lemma analyticAt_regularizedSpan (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ}
    (hs : 1/2≤s.re) (hsHalf : s≠1/2) : AnalyticAt ℂ (regularizedSpan χ A z) s := by
  apply (analyticAt_arch (q:=q) (by linarith)).mul
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_periodic_value (q:=q) A _ hsHalf).mul
    (analyticAt_const.mul (analyticAt_regularizedRow χ j j _ hs hsHalf))

lemma completed_eq_span_convergent (A : (Fin 2→Fin q)→ℂ)
    (heven : ∀ v,ringCoefficient q A (-v)=ringCoefficient q A v)
    (hA : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,
      ringCoefficient q A (BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v)=
        ringCoefficient q A v*KloostermanCosets.nebentypus χ γ)
    (z : ℍ) {s : ℂ} (hs : 1<s.re) : BinaryEpsteinContinuation.completed q A z s=span χ A z s := by
  rw [AllCuspEpsteinSpan.completed_eq_cusp_span χ A heven hA z hs]
  unfold span arch
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [AllCuspPrimitiveContinuation.row_eq_height χ j j _ hs]

/-- The genuine finite cusp span continues across the pole-one point after explicit regularization. -/
lemma regularized_eq_span_interior (A : (Fin 2→Fin q)→ℂ)
    (heven : ∀ v,ringCoefficient q A (-v)=ringCoefficient q A v)
    (hA : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,
      ringCoefficient q A (BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v)=
        ringCoefficient q A v*KloostermanCosets.nebentypus χ γ)
    (z : ℍ) {s : ℂ} (hs : 1/2<s.re) :
    BinaryEpsteinRegularized.regularized q A z s=regularizedSpan χ A z s := by
  let U : Set ℂ := {s | 1/2<s.re}
  have ho : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected
  have hf : AnalyticOnNhd ℂ (BinaryEpsteinRegularized.regularized q A z) U := by
    intro w hw
    apply BinaryEpsteinRegularized.analyticAt_regularized
    intro he
    have h := hw
    rw [he] at h
    norm_num [U] at h
  have hg : AnalyticOnNhd ℂ (regularizedSpan χ A z) U := by
    intro w hw
    apply analyticAt_regularizedSpan χ A z hw.le
    intro he
    have h := hw
    rw [he] at h
    norm_num [U] at h
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hc (z₀:=2) (by norm_num [U]) ?_ hs
  refine eventually_of_mem ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
    (by norm_num : 1<(2:ℂ).re)) (fun w (hw : 1<w.re)=>?_)
  have hw1 : w≠1 := by intro he;rw [he,one_re] at hw;linarith
  rw [BinaryEpsteinRegularized.regularized_eq q A z hw1,regularizedSpan_eq χ A z hw1,
    completed_eq_span_convergent χ A heven hA z hw]

/-- The genuine regularized cusp span holds on the closed critical half-plane away from half. -/
lemma regularized_eq_span_closed (A : (Fin 2→Fin q)→ℂ)
    (heven : ∀ v,ringCoefficient q A (-v)=ringCoefficient q A v)
    (hA : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,
      ringCoefficient q A (BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v)=
        ringCoefficient q A v*KloostermanCosets.nebentypus χ γ)
    (z : ℍ) {s : ℂ} (hs : 1/2≤s.re) (hsHalf : s≠1/2) :
    BinaryEpsteinRegularized.regularized q A z s=regularizedSpan χ A z s := by
  let δ : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  let w : ℕ→ℂ := fun n=>s+(δ n:ℂ)
  have hδpos (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  have hw (n : ℕ) : 1/2<(w n).re := by
    simp only [w,add_re,ofReal_re]
    linarith [hδpos n]
  have hdlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hwlim : Tendsto w atTop (𝓝 s) := by
    have hh := (tendsto_const_nhds (x:=s)).add (Complex.continuous_ofReal.continuousAt.tendsto.comp hdlim)
    simpa only [w,Function.comp_def,ofReal_zero,add_zero] using hh
  have hs0 : s≠0 := by intro he;rw [he,zero_re] at hs;linarith
  have hl := (BinaryEpsteinRegularized.analyticAt_regularized q A z hs0).continuousAt.tendsto.comp hwlim
  have hr := (analyticAt_regularizedSpan χ A z hs hsHalf).continuousAt.tendsto.comp hwlim
  have heq : (fun n=>BinaryEpsteinRegularized.regularized q A z (w n))=
      (fun n=>regularizedSpan χ A z (w n)) :=
    funext (fun n=>regularized_eq_span_interior χ A heven hA z (hw n))
  change Tendsto (fun n=>BinaryEpsteinRegularized.regularized q A z (w n)) atTop _ at hl
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

/-- Actual completed theta cusp-span identity on the closed critical half-plane, retaining every
original finite periodic L-coefficient and the full Gamma/q/width normalization. -/
lemma completed_eq_span_closed (A : (Fin 2→Fin q)→ℂ)
    (heven : ∀ v,ringCoefficient q A (-v)=ringCoefficient q A v)
    (hA : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,
      ringCoefficient q A (BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v)=
        ringCoefficient q A v*KloostermanCosets.nebentypus χ γ)
    (z : ℍ) {s : ℂ} (hs : 1/2≤s.re) (hsHalf : s≠1/2) (hs1 : s≠1) :
    BinaryEpsteinContinuation.completed q A z s=span χ A z s := by
  have h := regularized_eq_span_closed χ A heven hA z hs hsHalf
  rw [BinaryEpsteinRegularized.regularized_eq q A z hs1,regularizedSpan_eq χ A z hs1] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) h

end DirichletWeylBound.AllCuspRegularizedSpan
