module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.UniformDensityJetMass

/-- Multiplying a genuine smooth density by a fixed smooth weight preserves quantitative
frequency-integrated parameter jets, with the actual Leibniz constant. -/
theorem multiply {H : Type*}[NormedAddCommGroup H][NormedSpace ℝ H]
    {G : H×ℝ→ℂ}(hG : ContDiff ℝ ∞ G){w : H→ℂ}(hw : ContDiff ℝ ∞ w)
    (N : ℕ)(z : H){A B : ℝ}(_hA : 0≤A)(hB : 0≤B)
    (hwj : ∀i≤N,‖iteratedFDeriv ℝ i w z‖≤B)
    (hgi : ∀i≤N,Integrable (fun y : ℝ=>iteratedFDeriv ℝ i (fun x=>G (x,y)) z))
    (hgm : ∀i≤N,(∫y : ℝ,‖iteratedFDeriv ℝ i (fun x=>G (x,y)) z‖)≤A) :
    Integrable (fun y : ℝ=>iteratedFDeriv ℝ N (fun x=>w x*G (x,y)) z) ∧
      (∫y : ℝ,‖iteratedFDeriv ℝ N (fun x=>w x*G (x,y)) z‖)≤2^N*B*A := by
  let Q : H×ℝ→ℂ := fun p=>w p.1*G p
  have hQ : ContDiff ℝ ∞ Q := (hw.comp contDiff_fst).mul hG
  have hm : Continuous (fun y : ℝ=>iteratedFDeriv ℝ N (fun x=>Q (x,y)) z) := by
    have he : (fun y : ℝ=>iteratedFDeriv ℝ N (fun x=>Q (x,y)) z)=
        fun y=>PartialJetNorm.restrictFirst N (iteratedFDeriv ℝ N Q (z,y)) := by
      funext y
      exact PartialJetNorm.slice_eq hQ N z y
    rw [he]
    exact (PartialJetNorm.restrictFirst N).continuous.comp
      ((hQ.iteratedFDeriv_right (by simp : ∞+N≤∞)).continuous.comp (continuous_const.prodMk continuous_id))
  let term (i : ℕ)(y : ℝ) := (N.choose i:ℝ)*‖iteratedFDeriv ℝ i w z‖*
    ‖iteratedFDeriv ℝ (N-i) (fun x=>G (x,y)) z‖
  have hterm (i : ℕ)(_hi : i∈Finset.range (N+1)) : Integrable (term i) :=
    ((hgi (N-i) (by omega)).norm).const_mul _
  have hb (y : ℝ) : ‖iteratedFDeriv ℝ N (fun x=>w x*G (x,y)) z‖≤∑i∈Finset.range (N+1),term i y := by
    exact norm_iteratedFDeriv_mul_le hw (hG.comp (contDiff_id.prodMk contDiff_const)) z (by simp)
  have hint : Integrable (fun y : ℝ=>∑i∈Finset.range (N+1),term i y) :=
    integrable_finsetSum _ hterm
  have hi : Integrable (fun y : ℝ=>iteratedFDeriv ℝ N (fun x=>w x*G (x,y)) z) :=
    hint.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine ⟨hi,?_⟩
  have hsum : (∑i∈Finset.range (N+1),(N.choose i:ℝ))=2^N := by exact_mod_cast Nat.sum_range_choose N
  calc
    _ ≤ ∫y : ℝ,∑i∈Finset.range (N+1),term i y := integral_mono hi.norm hint hb
    _ = ∑i∈Finset.range (N+1),∫y : ℝ,term i y := integral_finsetSum _ hterm
    _ ≤ ∑i∈Finset.range (N+1),(N.choose i:ℝ)*B*A := by
      apply Finset.sum_le_sum
      intro i hi
      dsimp [term]
      rw [integral_const_mul]
      have hiN : i≤N := by have := Finset.mem_range.mp hi;omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hwj i hiN) (by positivity))
        (hgm (N-i) (by omega)) (integral_nonneg (fun _=>norm_nonneg _))
        (mul_nonneg (by positivity) hB)
    _ = _ := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hsum]

end DirichletWeylBound.UniformDensityJetMass
