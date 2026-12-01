module

import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPartialIBP
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Finset Set
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallProductJets

lemma weighted_mul_bound (n : ℕ) {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {u A B K : ℝ} (hA : 0≤A) (_hB : 0≤B) (hK : 0≤K)
    (hfa : ∀ j≤n, ‖iteratedDeriv j f u‖≤A*K^j)
    (hgb : ∀ j≤n, ‖iteratedDeriv j g u‖≤B*K^j) :
    ‖iteratedDeriv n (fun v => f v*g v) u‖≤(∑j∈range (n+1),(n.choose j : ℝ))*A*B*K^n := by
  apply (CompactPartialIBP.norm_iteratedDeriv_mul_le hf hg u n).trans
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ (n.choose j : ℝ)*(A*K^j)*(B*K^(n-j)) := by gcongr; exact hfa j hjn; exact hgb (n-j) (Nat.sub_le _ _)
    _ = _ := by rw [show (n.choose j : ℝ)*(A*K^j)*(B*K^(n-j))=(n.choose j : ℝ)*A*B*(K^j*K^(n-j)) by ring,← pow_add,Nat.add_sub_of_le hjn]

lemma exists_product_constant (n : ℕ) : ∃ L : ℝ, 0<L ∧
    ∀ (f g : ℝ → ℂ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ u A B K : ℝ, 0≤A → 0≤B → 1≤K →
    (∀ j≤n, ‖iteratedDeriv j f u‖≤A*K^j) →
    (∀ j≤n, ‖iteratedDeriv j g u‖≤B*K^j) →
    ∀ j≤n, ‖iteratedDeriv j (fun v => f v*g v) u‖≤L*A*B*K^j := by
  refine ⟨2^n,by positivity,?_⟩
  intro f g hf hg u A B K hA hB hK hfa hgb j hj
  apply (weighted_mul_bound j hf hg hA hB (by linarith) (fun i hi => hfa i (hi.trans hj))
    (fun i hi => hgb i (hi.trans hj))).trans
  have hsum : (∑i∈range (j+1),(j.choose i : ℝ))=(2 : ℝ)^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hsum]
  gcongr
  norm_num

end DirichletWeylBound.ShortSmallProductJets
