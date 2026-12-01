module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.Trigonometric

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ExponentialPhaseTailJets
open ExponentialPhaseCoefficients

def jet : ℕ → ℝ → ℝ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, _, a => a
  | n+1, p, s, a => deriv (fun u => invDeriv p s u*jet n p s a u)

lemma contDiffOn_jet (n : ℕ) (p s : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) :
    ContDiffOn ℝ ∞ (jet n p s a) (domain p s) := by
  induction n with
  | zero => exact ha.contDiffOn
  | succ n ih => exact ((contDiffOn_invDeriv p s).mul ih).deriv_of_isOpen (isOpen_domain p s) (by simp)

lemma tsupport_jet_subset (n : ℕ) (p s : ℝ) (a : ℝ → ℂ) : tsupport (jet n p s a) ⊆ tsupport a := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact tsupport_deriv_subset.trans (tsupport_mul_subset_right.trans ih)

lemma support_jet_subset (n : ℕ) (p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support a ⊆ Icc u₀ u₁) : Function.support (jet n p s a) ⊆ Icc u₀ u₁ :=
  (subset_closure (s := Function.support (jet n p s a))).trans
    ((tsupport_jet_subset n p s a).trans (closure_minimal hs isClosed_Icc))

lemma contDiff_of_support_subset {f : ℝ → ℂ} {S K : Set ℝ} (hS : IsOpen S) (hK : IsClosed K)
    (hf : ContDiffOn ℝ ∞ f S) (hs : Function.support f ⊆ K) (hKS : K ⊆ S) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ S
  · exact hf.contDiffAt (hS.mem_nhds hu)
  · have huK : u ∉ K := fun h => hu (hKS h)
    have he : f =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds huK] with v hv
      exact not_not.mp (fun h => hv (hs h))
    exact contDiffAt_const.congr_of_eventuallyEq he

lemma contDiff_jet (n : ℕ) (p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁) (hd : Icc u₀ u₁ ⊆ domain p s) : ContDiff ℝ ∞ (jet n p s a) :=
  contDiff_of_support_subset (isOpen_domain p s) isClosed_Icc (contDiffOn_jet n p s ha)
    (support_jet_subset n p s hs) hd

lemma contDiff_divided_jet (n : ℕ) (p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁) (hd : Icc u₀ u₁ ⊆ domain p s) :
    ContDiff ℝ ∞ (fun u => invDeriv p s u*jet n p s a u) :=
  contDiff_of_support_subset (isOpen_domain p s) isClosed_Icc
    ((contDiffOn_invDeriv p s).mul (contDiffOn_jet n p s ha))
    (fun u hu => support_jet_subset n p s hs (by
      intro h
      exact hu (by simp only [h,mul_zero]))) hd

lemma hasDerivAt_divided_jet (n : ℕ) (p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁) (hd : Icc u₀ u₁ ⊆ domain p s) (u : ℝ) :
    HasDerivAt (fun u => invDeriv p s u*jet n p s a u) (jet (n+1) p s a u) u :=
  ((contDiff_divided_jet n p s ha hs hd).differentiable (by simp) u).hasDerivAt

lemma exists_jet_deriv_bound (n k : ℕ) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ p s : ℝ, p ∈ Icc (0 : ℝ) 1 → ∀ a : ℝ → ℂ,
      ContDiff ℝ ∞ a → ∀ B : ℝ, 0 ≤ B → ∀ u : ℝ, u ≤ b → c ≤ |p*Real.exp u-s| →
      (∀ j ≤ n+k, ‖iteratedDeriv j a u‖ ≤ B) → ‖iteratedDeriv k (jet n p s a) u‖ ≤ C*B := by
  induction n generalizing k with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro p s hp a ha B hB u hu hd hb
    simpa only [jet,zero_add,one_mul] using hb k (by omega)
  | succ n ih =>
    choose c₀ hc₀ hb₀ using ih
    obtain ⟨D,hD,hDb⟩ := exists_inverse_deriv_bound (k+1) b hc
    let C : ℝ := 1+∑ i ∈ Finset.range (k+2), ((k+1).choose i : ℝ)*D*c₀ (k+1-i)
    have hC : 0 < C := by
      have hh : 0 ≤ ∑ i ∈ Finset.range (k+2), ((k+1).choose i : ℝ)*D*c₀ (k+1-i) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD.le) (hc₀ _).le)
      dsimp [C]
      linarith
    refine ⟨C,hC,?_⟩
    intro p s hp a ha B hB u hu hd hb
    have huD : u ∈ domain p s := abs_pos.mp (hc.trans_le hd)
    change ‖iteratedDeriv k (deriv (fun v => invDeriv p s v*jet n p s a v)) u‖ ≤ _
    rw [← iteratedDeriv_succ']
    apply (norm_iteratedDeriv_mul_le (isOpen_domain p s) (contDiffOn_invDeriv p s) (contDiffOn_jet n p s ha) huD (k+1)).trans
    have he : ∑ i ∈ Finset.range (k+2), ((k+1).choose i : ℝ)*D*(c₀ (k+1-i)*B) =
        (∑ i ∈ Finset.range (k+2), ((k+1).choose i : ℝ)*D*c₀ (k+1-i))*B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      _ ≤ ∑ i ∈ Finset.range (k+2), ((k+1).choose i : ℝ)*D*(c₀ (k+1-i)*B) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ k+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hDb p s hp i hi' u hu hd).1 (by positivity))
          (hb₀ (k+1-i) p s hp a ha B hB u hu hd (fun j hj => hb j (by omega))) (norm_nonneg _) (by positivity)
      _ = _ := he
      _ ≤ C*B := by dsimp [C]; gcongr; linarith

end DirichletWeylBound.ExponentialPhaseTailJets
