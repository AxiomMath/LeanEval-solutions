module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspRowParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenPeriodicThreshold
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPoleSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringGammaStrip

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspThresholdGerm
open Classical Complex Filter Set Topology AllCuspLogPackets AllCuspComplexLogPackets
open AllCuspFiniteCells AllCuspFiniteRowKernel FiniteRowCharacterProjection PeriodicRowLFunction
open EvenPeriodicThreshold CanonicalMeromorphicPrincipalPart
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine analytic extension germ of the actual scattering matrix at one-half. -/
def extension (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (scale χ i j:ℂ)^(-(2*s))*AllCuspPrimitiveRows.multiplicity χ i j*
    ∑ ψ : DirichletCharacter ℂ q,EvenPeriodicThreshold.extension (⟨q,NeZero.pos q⟩:ℕ+)
      (mass (⟨q,NeZero.pos q⟩:ℕ+) (project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ)) ψ (2*s)

lemma analyticAt_extension (i j : SingularCusp χ) : AnalyticAt ℂ (extension χ i j) (1/2:ℂ) := by
  have hc : (scale χ i j:ℂ) ≠ 0 := ofReal_ne_zero.mpr (scale_pos χ i j).ne'
  have hp := (((differentiable_id.const_mul (2:ℂ)).neg).const_cpow (Or.inl hc)).analyticAt (1/2:ℂ)
  apply (hp.mul analyticAt_const).mul
  apply Finset.analyticAt_fun_sum
  intro ψ hψ
  have hg := EvenPeriodicThreshold.analyticAt_extension (⟨q,NeZero.pos q⟩:ℕ+)
    (mass (⟨q,NeZero.pos q⟩:ℕ+) (project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ)) ψ
    (ProjectedMassAtZero.mass_zero (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ)
  have he : 2*(1/2:ℂ)=1 := by ring
  exact (he.symm ▸ hg).comp (f:=fun s : ℂ=>2*s) (analyticAt_const.mul analyticAt_id)

lemma sum_quotient (n : ℕ+) (K : ZMod n → ZMod n → ℂ) (w : ℂ) :
    (∑ ψ : DirichletCharacter ℂ n,quotient n (mass n (project n K ψ)) ψ w)=
      (Gammaℝ (w-1)/Gammaℝ w)*FiniteRowContinuation.continued n K w := by
  unfold quotient FiniteRowContinuation.continued
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ hψ
  ring

lemma continued_eq_sum (i j : SingularCusp χ) {s : ℂ} (hs : 0<s.re) :
    AllCuspScatteringContinuation.continued χ i j s=
      (scale χ i j:ℂ)^(-(2*s))*AllCuspPrimitiveRows.multiplicity χ i j*
        ∑ ψ : DirichletCharacter ℂ q,quotient (⟨q,NeZero.pos q⟩:ℕ+)
          (mass (⟨q,NeZero.pos q⟩:ℕ+) (project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ)) ψ (2*s) := by
  have he := sum_quotient (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) (2*s)
  apply Eq.trans ?_ (congrArg (fun z : ℂ=>(scale χ i j:ℂ)^(-(2*s))*AllCuspPrimitiveRows.multiplicity χ i j*z) he.symm)
  rw [ScatteringGammaStrip.gamma_ratio hs]
  unfold AllCuspScatteringContinuation.continued
  ring

lemma continued_eq_extension (i j : SingularCusp χ) {s : ℂ}
    (hs : 1/4<s.re ∧ s.re<3/4) (hsHalf : s ≠ 1/2) :
    AllCuspScatteringContinuation.continued χ i j s=extension χ i j s := by
  rw [continued_eq_sum χ i j (by linarith [hs.1])]
  unfold extension
  congr 1
  apply Finset.sum_congr rfl
  intro ψ hψ
  have hw1 : 2*s ≠ 1 := by intro he; apply hsHalf; linear_combination he/2
  exact quotient_eq_extension (⟨q,NeZero.pos q⟩:ℕ+)
    (mass (⟨q,NeZero.pos q⟩:ℕ+) (project (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ))
    (AllCuspRowParity.mass_even χ i j ψ) ψ (by simp; constructor <;> linarith [hs.1,hs.2]) hw1

/-- Equality is on a punctured neighborhood, without replacing the formula's assigned point value. -/
lemma scattering_germ (i j : SingularCusp χ) :
    AllCuspScatteringContinuation.continued χ i j =ᶠ[𝓝[≠] (1/2:ℂ)] extension χ i j := by
  have hn : ∀ᶠ s : ℂ in 𝓝 (1/2:ℂ), 1/4<s.re ∧ s.re<3/4 :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hsHalf
  exact continued_eq_extension χ i j hs hsHalf

/-- The actual compact packet also has a genuine analytic extension germ at the threshold. -/
def kernelExtension (i j : SingularCusp χ) (g h : Test) (s : ℂ) : ℂ :=
  CompactReflectedLaplace.pair g.val h.val s*extension χ j i s

lemma analyticAt_kernelExtension (i j : SingularCusp χ) (g h : Test) :
    AnalyticAt ℂ (kernelExtension χ i j g h) (1/2:ℂ) :=
  ((CompactReflectedLaplace.differentiable_pair g.property.1.continuous g.property.2
    h.property.1.continuous h.property.2).analyticAt _).mul (analyticAt_extension χ j i)

lemma kernel_germ (i j : SingularCusp χ) (g h : Test) :
    AllCuspMeromorphicPacket.kernel χ i j g h =ᶠ[𝓝[≠] (1/2:ℂ)] kernelExtension χ i j g h := by
  filter_upwards [scattering_germ χ j i] with s hs
  exact congrArg (fun z=>CompactReflectedLaplace.pair g.val h.val s*z) hs

/-- The possible threshold pole is proved removable in the actual meromorphic germ. -/
lemma poleOrder_half (i j : SingularCusp χ) (g h : Test) :
    AllCuspPacketPrincipalParts.poleOrder χ i j g h (1/2:ℂ)=0 := by
  have he := meromorphicOrderAt_congr (kernel_germ χ i j g h)
  have hz := AllCuspPoleSupport.polarOrder_zero_of_analyticAt (analyticAt_kernelExtension χ i j g h)
  change meromorphicPolarOrderAt (AllCuspMeromorphicPacket.kernel χ i j g h) (1/2:ℂ)=0
  simpa only [meromorphicPolarOrderAt,←he] using hz

/-- On the closed critical half-plane only the actual pole at one can remain. -/
lemma pole_support_one (i j : SingularCusp χ) (g h : Test) {s : ℂ}
    (hs : 1/2≤s.re) (hp : 0<AllCuspPacketPrincipalParts.poleOrder χ i j g h s) : s=1 := by
  rcases AllCuspPoleSupport.pole_support χ i j g h hs hp with he | he
  · rw [he,poleOrder_half] at hp
    omega
  · exact he

end DirichletWeylBound.AllCuspThresholdGerm
