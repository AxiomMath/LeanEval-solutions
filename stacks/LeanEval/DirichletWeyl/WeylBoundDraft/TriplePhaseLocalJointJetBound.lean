module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseJointJetBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.TriplePhaseLocalJointJetBound
open TriplePhaseParameterJets
variable {d : ℕ}

/-- A genuine local parameter cutoff can be removed from every Gaussian parameter jet. -/
lemma family_jets_cutoff (s : ℝ) (F : Param d × TriplePhaseGeometry.Vector → ℂ)
    (p : Param d) (ψ : ContDiffBump p) (n : ℕ) (u : ℝ) :
    iteratedFDeriv ℝ n (family s (fun x => (ψ x.1:ℂ)*F x) u) p =
      iteratedFDeriv ℝ n (family s F u) p := by
  have he : family s (fun x => (ψ x.1:ℂ)*F x) u =ᶠ[𝓝 p] family s F u := by
    filter_upwards [ψ.eventuallyEq_one] with z hz
    simp only [family,hz,Pi.one_apply,Complex.ofReal_one,one_mul]
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

/-- Only compact spatial support is needed for the sharp full mixed Gaussian jet bound.
The proof inserts an actual compact parameter bump equal to one near the evaluation point. -/
theorem exists_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (s : ℝ), s^2=1 → ∀ (F : Param d × TriplePhaseGeometry.Vector → ℂ), ContDiff ℝ ∞ F →
    ∀ (L : Set TriplePhaseGeometry.Vector), IsCompact L →
      (∀ p z, z ∉ L → F (p,z) = 0) →
      ∀ (n : ℕ) (p : Param d) (B : ℝ), 0 ≤ B →
      (∀ k ≤ 2*j+4, ∀ z ∈ L, ‖iteratedFDeriv ℝ (n+k) F (p,z)‖ ≤ B) →
      ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (family s F u) p) (Real.log X)‖ ≤
        C*(volume L).toReal*B*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseJointJetBound.exists_bound (d := d) j
  refine ⟨C,hC,?_⟩
  intro s hs F hF L hL hz n p B hB hmass X hX
  let ψ : ContDiffBump p := ⟨1,2,by norm_num,by norm_num⟩
  let G : Param d × TriplePhaseGeometry.Vector → ℂ := fun x => (ψ x.1:ℂ)*F x
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp contDiff_fst)).mul hF
  have hGzero : ∀ x : Param d × TriplePhaseGeometry.Vector, x ∉ tsupport ψ ×ˢ L → G x=0 := by
    intro x hx
    by_cases hp : x.1∈tsupport ψ
    · simp only [G,hz x.1 x.2 (fun h => hx ⟨hp,h⟩),mul_zero]
    · simp only [G,image_eq_zero_of_notMem_tsupport hp,Complex.ofReal_zero,zero_mul]
  have hjet (k : ℕ) (z : TriplePhaseGeometry.Vector) :
      iteratedFDeriv ℝ k G (p,z)=iteratedFDeriv ℝ k F (p,z) := by
    have he : G =ᶠ[𝓝 (p,z)] F := by
      have ht := ψ.eventuallyEq_one.comp_tendsto (continuous_fst.tendsto (p,z))
      filter_upwards [ht] with x hx
      change ψ x.1=1 at hx
      simp only [G,hx,Complex.ofReal_one,one_mul]
    exact (he.iteratedFDeriv ℝ k).eq_of_nhds
  have he : (fun u => iteratedFDeriv ℝ n (family s G u) p)=
      (fun u => iteratedFDeriv ℝ n (family s F u) p) :=
    funext (family_jets_cutoff s F p ψ n)
  rw [← he]
  exact hb s hs G hG (tsupport ψ) L ψ.hasCompactSupport hL hGzero n p B hB
    (fun k hk z hzl => by rw [hjet]; exact hmass k hk z hzl) X hX

end DirichletWeylBound.TriplePhaseLocalJointJetBound
