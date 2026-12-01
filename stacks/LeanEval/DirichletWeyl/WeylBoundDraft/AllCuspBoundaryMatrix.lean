module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringAdjoint
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspBoundaryMatrix
open Classical Complex Set Filter Topology AllCuspLogPackets AllCuspThresholdGerm
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual scattering entry, filled only by its genuine analytic threshold germ. -/
def patched (i j : SingularCusp χ) : ℂ→ℂ :=
  Function.update (AllCuspScatteringContinuation.continued χ i j) (1/2) (extension χ i j (1/2))

lemma patched_eq (i j : SingularCusp χ) {s : ℂ} (hs : s≠1/2) :
    patched χ i j s=AllCuspScatteringContinuation.continued χ i j s := Function.update_of_ne hs _ _

lemma analyticAt_patched (i j : SingularCusp χ) {s : ℂ} (hs : 1/2≤s.re) (hs1 : s≠1) :
    AnalyticAt ℂ (patched χ i j) s := by
  by_cases hh : s=1/2
  · subst s
    have he : patched χ i j =ᶠ[𝓝[≠] (1/2:ℂ)] extension χ i j :=
      (Function.update_eventuallyEq_nhdsNE _ _ _ _).trans (scattering_germ χ i j)
    have hn := eventuallyEq_nhds_of_eventuallyEq_nhdsNE he (by simp [patched])
    exact (analyticAt_extension χ i j).congr hn.symm
  · apply (AllCuspScatteringRegularity.analyticAt_continued χ i j hs hh hs1).congr
    filter_upwards [isOpen_ne.mem_nhds hh] with z hz
    exact (patched_eq χ i j hz).symm

/-- Genuine entrywise adjoint relation on the entire critical line, including the filled threshold. -/
lemma patched_adjoint (i j : SingularCusp χ) (t : ℝ) :
    patched χ j i (conj ((1/2:ℂ)+I*(t:ℂ)))=conj (patched χ i j ((1/2:ℂ)+I*(t:ℂ))) := by
  let s : ℂ := (1/2:ℂ)+I*(t:ℂ)
  let δ : ℕ→ℝ := fun n=> (1/((n:ℝ)+1))/8
  let z : ℕ→ℂ := fun n=>s+(δ n:ℂ)
  have hδpos (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n≤1/8 := by
    dsimp [δ]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (div_le_self (by norm_num : (0:ℝ)≤1) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  have hs : s.re=1/2 := by simp [s]
  have hzre (n : ℕ) : 1/2<(z n).re ∧ (z n).re<1 := by
    simp only [z,add_re,ofReal_re,hs]
    constructor <;> linarith [hδpos n,hδle n]
  have hn (n : ℕ) : z n≠1/2 ∧ conj (z n)≠1/2 ∧ z n≠1 := by
    refine ⟨?_,?_,?_⟩ <;> intro he
    · have hr := congrArg Complex.re he; norm_num at hr; linarith [(hzre n).1]
    · have hr := congrArg Complex.re he; norm_num at hr; linarith [(hzre n).1]
    · have hr := congrArg Complex.re he; norm_num at hr; linarith [(hzre n).2]
  have he (n : ℕ) : patched χ j i (conj (z n))=conj (patched χ i j (z n)) := by
    rw [patched_eq χ j i (hn n).2.1,patched_eq χ i j (hn n).1]
    exact AllCuspScatteringAdjoint.continued_adjoint_interior χ i j (hzre n).1 (hn n).2.2
  have hdlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 8
  have hzlim : Tendsto z atTop (𝓝 s) := by
    have hh := (tendsto_const_nhds (x:=s)).add (Complex.continuous_ofReal.continuousAt.tendsto.comp hdlim)
    simpa only [z,Function.comp_def,ofReal_zero,add_zero] using hh
  have hs1 : s≠1 := by intro he; norm_num [he] at hs
  have hcs1 : conj s≠1 := by intro he; have hr := congrArg Complex.re he; simp only [conj_re,one_re] at hr; linarith
  have hl := ((analyticAt_patched χ j i (s:=conj s) (by simpa using hs.ge) hcs1).continuousAt.tendsto).comp
    (Complex.continuous_conj.continuousAt.tendsto.comp hzlim)
  have hr := Complex.continuous_conj.continuousAt.tendsto.comp
    (((analyticAt_patched χ i j hs.ge hs1).continuousAt.tendsto).comp hzlim)
  have heq : (fun n=>patched χ j i (conj (z n)))=(fun n=>conj (patched χ i j (z n))) := funext he
  change Tendsto (fun n=>patched χ j i (conj (z n))) atTop _ at hl
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

/-- Row i, column j is the literal j,i entry appearing in the original critical Gram. -/
def matrix (t : ℝ) : Matrix (SingularCusp χ) (SingularCusp χ) ℂ :=
  fun i j=>patched χ j i ((1/2:ℂ)+I*(t:ℂ))

lemma matrix_adjoint (t : ℝ) : (matrix χ t).conjTranspose=matrix χ (-t) := by
  ext i j
  change conj (patched χ i j ((1/2:ℂ)+I*(t:ℂ)))=patched χ j i ((1/2:ℂ)+I*((-t:ℝ):ℂ))
  have he : conj ((1/2:ℂ)+I*(t:ℂ))=(1/2:ℂ)+I*((-t:ℝ):ℂ) := by
    simp only [map_add,map_mul,map_div₀,map_one,map_ofNat,conj_I,conj_ofReal,ofReal_neg]
    ring
  exact (patched_adjoint χ i j t).symm.trans (congrArg (patched χ j i) he)

end DirichletWeylBound.AllCuspBoundaryMatrix
