module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitivePacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2BoundaryIdentification
public import Mathlib.Analysis.Normed.Group.Tannery

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspSchwartzPrimitiveWave
open Classical Complex MeasureTheory Filter Topology AllCuspLogPackets AllCuspCellCode
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal normalized logarithmic primitive height in the original cusp coordinates. -/
def logHeight (j : SingularCusp χ) (z : UpperHalfPlane) (n : BinaryLatticeGCD.Primitive) : ℝ :=
  Real.log ((BinaryPrimitiveMatrices.representative n • ((RationalCuspAtlas.matrix j.val)⁻¹ • z)).im/(width χ j:ℝ))

/-- The displayed original primitive summand for an arbitrary physical Schwartz amplitude. -/
def term (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) : ℂ :=
  conj (AllCuspFiniteRowKernel.rowKernel χ j j (n.val 1:ZMod q) (n.val 0:ZMod q))*
    (Real.exp (logHeight χ j z n/2):ℂ)*g (logHeight χ j z n)

/-- Actual primitive extension, retaining both signs and the original width/(2q) factor. -/
def value (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) (z : UpperHalfPlane) : ℂ :=
  (width χ j:ℂ)/(2*(q:ℂ))*∑' n : BinaryLatticeGCD.Primitive,term χ j g z n

lemma term_approx (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) (m : ℕ) :
    term χ j (SchwartzCompactCutoff.approx g m).val z n=
      SchwartzCompactCutoff.cut m (logHeight χ j z n)*term χ j g z n := by
  unfold term
  rw [SchwartzCompactCutoff.approx_apply]
  ring

lemma norm_term_approx_le (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) (m : ℕ) :
    ‖term χ j (SchwartzCompactCutoff.approx g m).val z n‖≤‖term χ j g z n‖ := by
  rw [term_approx,norm_mul]
  exact (mul_le_mul_of_nonneg_right (ShortSmallCutoff.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _)

lemma tendsto_term_approx (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) (z : UpperHalfPlane)
    (n : BinaryLatticeGCD.Primitive) :
    Tendsto (fun m : ℕ=>term χ j (SchwartzCompactCutoff.approx g m).val z n) atTop (𝓝 (term χ j g z n)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [SchwartzCompactCutoff.eventually_approx g (logHeight χ j z n)] with m hm
  unfold term
  rw [hm.self_of_nhds]

lemma tendsto_value_approx (j : SingularCusp χ) (g : SchwartzMap ℝ ℂ) (z : UpperHalfPlane)
    (hs : Summable (fun n : BinaryLatticeGCD.Primitive=>‖term χ j g z n‖)) :
    Tendsto (fun m : ℕ=>value χ j (SchwartzCompactCutoff.approx g m).val z) atTop (𝓝 (value χ j g z)) := by
  exact (tendsto_tsum_of_dominated_convergence hs (tendsto_term_approx χ j g z)
    (Eventually.of_forall (fun m n=>norm_term_approx_le χ j g z n m))).const_mul _

lemma approximant_series (j : SingularCusp χ) (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (m : ℕ) (z : UpperHalfPlane) :
    AllCuspComplexSeries.series χ j (AllCuspCompactSynthesis.test (AllCuspSchwartzSynthesis.tests χ g m j)) z=
      value χ j (SchwartzCompactCutoff.approx (g j) m).val z := by
  rw [AllCuspPrimitivePacket.series_formula]
  rfl

lemma packet_ae (j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    (AllCuspComplexLogPackets.packet χ j g : UpperHalfPlane→ℂ)=ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      AllCuspComplexSeries.series χ j g :=
  (AllCuspComplexSeries.memLp χ j g).coeFn_toLp

lemma approximant_ae (g : SingularCusp χ→SchwartzMap ℝ ℂ) (m : ℕ) :
    (AllCuspSchwartzSynthesis.approximant χ g m : UpperHalfPlane→ℂ)=ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      fun z=>∑ j : SingularCusp χ,value χ j (SchwartzCompactCutoff.approx (g j) m).val z := by
  have hs := Lp.coeFn_finsetSum Finset.univ
    (fun j : SingularCusp χ=>AllCuspComplexLogPackets.packet χ j
      (AllCuspCompactSynthesis.test (AllCuspSchwartzSynthesis.tests χ g m j)))
  apply hs.trans
  have ht := eventuallyEq_sum (s:=Finset.univ) (fun (j : SingularCusp χ) _=>
    (packet_ae χ j _).trans (Eventually.of_forall (fun z=>approximant_series χ j g m z)))
  filter_upwards [ht] with z hz
  simpa only [Finset.sum_apply] using hz

/-- Actual strong-L2 cutoff synthesis agrees a.e. with the literal primitive extension whenever
its displayed original summands are pointwise norm-summable. No column/synthesis identity is
assumed: the proof uses the original compact packets, exact primitive reindexing, dominated
summation and the actual L2 convergence theorem. -/
lemma wave_ae (hχ : χ^2≠1) (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hs : ∀ (j : SingularCusp χ) (z : UpperHalfPlane),
      Summable (fun n : BinaryLatticeGCD.Primitive=>‖term χ j (g j) z n‖)) :
    (AllCuspSchwartzSynthesis.wave χ g : UpperHalfPlane→ℂ)=ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      fun z=>∑ j : SingularCusp χ,value χ j (g j) z := by
  apply L2BoundaryIdentification.ae_eq _ _ _ _ (AllCuspSchwartzSynthesis.tendsto_wave χ hχ g) (approximant_ae χ g)
  intro z
  exact tendsto_finsetSum _ (fun j hj=>tendsto_value_approx χ j (g j) z (hs j z))

end DirichletWeylBound.AllCuspSchwartzPrimitiveWave
