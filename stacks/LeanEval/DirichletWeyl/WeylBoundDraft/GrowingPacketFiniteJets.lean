module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketElementaryJets

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GrowingPacketFiniteJets

open Complex Finset
open scoped ContDiff

lemma exists_initial_segment_constant (a : ℕ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, r ≤ n → a r ≤ C := by
  let C := 1+∑ r ∈ range (n+1), |a r|
  have hs : 0 ≤ ∑ r ∈ range (n+1), |a r| := sum_nonneg fun r _ => abs_nonneg _
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro r hr
  have h := single_le_sum (fun i (_hi : i ∈ range (n+1)) => abs_nonneg (a i))
    (show r ∈ range (n+1) by simpa only [mem_range,Nat.lt_succ_iff] using hr)
  exact (le_abs_self _).trans (h.trans (by dsimp [C]; linarith))

def JetBound (n : ℕ) (f : ℝ → ℂ) (u A : ℝ) : Prop :=
  ∀ r : ℕ, r ≤ n → ‖iteratedDeriv r f u‖ ≤ A

lemma JetBound.mono {n : ℕ} {f : ℝ → ℂ} {u A B : ℝ} (hf : JetBound n f u A) (h : A ≤ B) :
    JetBound n f u B := fun r hr => (hf r hr).trans h

lemma exists_mul_constant (n : ℕ) : ∃ L : ℝ, 0 < L ∧
    ∀ (f g : ℝ → ℂ) (u A B : ℝ), ContDiffAt ℝ n f u → ContDiffAt ℝ n g u →
      0 ≤ A → 0 ≤ B → JetBound n f u A → JetBound n g u B →
      JetBound n (fun x => f x*g x) u (L*A*B) := by
  obtain ⟨L,hL,hb⟩ := exists_initial_segment_constant (fun r => ∑ i ∈ range (r+1), (r.choose i : ℝ)) n
  refine ⟨L,hL,?_⟩
  intro f g u A B hf hg hA hB hfa hgb r hr
  have h := GrowingPacketElementaryJets.norm_iteratedDeriv_mul_le r
    (hf.of_le (by exact_mod_cast hr)) (hg.of_le (by exact_mod_cast hr)) hA hB
    (fun i hi => hfa i (hi.trans hr)) (fun i hi => hgb i (hi.trans hr))
  exact h.trans (by gcongr; exact hb r hr)

end DirichletWeylBound.GrowingPacketFiniteJets
