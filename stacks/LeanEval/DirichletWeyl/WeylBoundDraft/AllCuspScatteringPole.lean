module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowRegularized

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringPole
open Complex AllCuspLogPackets AllCuspFiniteCells AllCuspFiniteRowKernel AllCuspComplexLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- All actual cusp normalization factors, unchanged. -/
def prefactor (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)/Gamma s *
    (scale χ i j:ℂ)^(-(2*s))*AllCuspPrimitiveRows.multiplicity χ i j

/-- Genuine analytic regularization at the possible pole s=1; the affine factor is exactly 1/2. -/
def completed (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (1/2:ℂ)*prefactor χ i j s*
    FiniteRowRegularized.regularized ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) (2*s)

lemma analyticAt_prefactor (i j : SingularCusp χ) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (prefactor χ i j) s := by
  unfold prefactor
  have hg : AnalyticAt ℂ (fun z : ℂ=>Gamma (z-1/2)) s :=
    (AllCuspScatteringRegularity.analyticAt_Gamma_region (.inl (by simp; linarith))).comp
      (f:=fun z : ℂ=>z-1/2) (analyticAt_id.sub analyticAt_const)
  have hc : (scale χ i j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos χ i j).ne'
  have hp := (((differentiable_id.const_mul (2:ℂ)).neg).const_cpow
    (c:=(scale χ i j:ℂ)) (Or.inl hc)).analyticAt s
  exact (((analyticAt_const.mul hg).div
    (AllCuspScatteringRegularity.analyticAt_Gamma_region (.inl (by linarith)))
    (Gamma_ne_zero_of_re_pos (by linarith))).mul hp).mul analyticAt_const

lemma analyticAt_completed (i j : SingularCusp χ) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (completed χ i j) s := by
  have hw : 1 < (2*s).re := by simp; linarith
  exact (analyticAt_const.mul (analyticAt_prefactor χ i j hs)).mul
    ((FiniteRowRegularized.analyticAt_regularized ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) hw).comp
      (f:=fun z : ℂ=>2*z) (analyticAt_const.mul analyticAt_id))

lemma completed_eq (i j : SingularCusp χ) {s : ℂ} (hs : s ≠ 1) :
    completed χ i j s=(s-1)*AllCuspScatteringContinuation.continued χ i j s := by
  have hw : 2*s ≠ 2 := by
    intro he
    apply hs
    calc s=(2*s)/2 := by ring
         _=1 := by rw [he]; norm_num
  have he := FiniteRowRegularized.regularized_eq (⟨q,NeZero.pos q⟩:ℕ+)
    (rowKernel (q:=q) χ i j) hw
  calc
    completed χ i j s = (1/2:ℂ)*prefactor χ i j s*((2*s-2)*
        FiniteRowContinuation.continued (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) (2*s)) :=
      congrArg (fun z : ℂ=>(1/2:ℂ)*prefactor χ i j s*z) he
    _ = _ := by unfold prefactor AllCuspScatteringContinuation.continued; ring

/-- Exact finite arithmetic value of the regularization at the pole. -/
lemma completed_one (i j : SingularCusp χ) :
    completed χ i j 1=(1/2:ℂ)*prefactor χ i j 1*
      ∑ ψ : DirichletCharacter ℂ q,
        ((∑ c : ZMod q,PeriodicRowLFunction.mass ⟨q,NeZero.pos q⟩
          (FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ) c)/(q:ℂ))/
            ψ.LFunction 2 := by
  rw [completed,mul_one]
  exact congrArg (fun z : ℂ=>(1/2:ℂ)*prefactor χ i j 1*z)
    (FiniteRowRegularized.regularized_two (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j))

/-- Actual compact-packet regularization, preserving source/target order and the reflected pair. -/
def kernelCompleted (i j : SingularCusp χ) (g h : Test) (s : ℂ) : ℂ :=
  CompactReflectedLaplace.pair g.val h.val s*completed χ j i s

lemma analyticAt_kernelCompleted (i j : SingularCusp χ) (g h : Test) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (kernelCompleted χ i j g h) s :=
  ((CompactReflectedLaplace.differentiable_pair g.property.1.continuous g.property.2
    h.property.1.continuous h.property.2).analyticAt s).mul (analyticAt_completed χ j i hs)

lemma kernelCompleted_eq (i j : SingularCusp χ) (g h : Test) {s : ℂ} (hs : s ≠ 1) :
    kernelCompleted χ i j g h s=(s-1)*AllCuspMeromorphicPacket.kernel χ i j g h s := by
  rw [kernelCompleted,completed_eq χ j i hs,AllCuspMeromorphicPacket.kernel]
  ring

end DirichletWeylBound.AllCuspScatteringPole
