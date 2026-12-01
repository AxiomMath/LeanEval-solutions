module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshTailCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshNormalForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.CoshTailAmplitudes
open CoshNormalForm CoshTailCoefficients

def complement (v : ℝ) : ℂ := 1 - (cutoff v : ℂ)

def cutoffSchwartz : SchwartzMap ℝ ℂ :=
  (cutoff.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp cutoff.contDiff)

lemma contDiff_complement : ContDiff ℝ ∞ complement :=
  contDiff_const.sub (Complex.ofRealCLM.contDiff.comp cutoff.contDiff)

lemma complement_zero {v : ℝ} (hv : |v| ≤ 1) : complement v = 0 := by
  simp [complement, cutoff_one hv]

lemma exists_complement_deriv_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ i ≤ n, ∀ v : ℝ, ‖iteratedDeriv i complement v‖ ≤ C := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range (n+1), SchwartzMap.seminorm ℝ 0 i cutoffSchwartz
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun i hi v => ?_⟩
  have he : complement = fun v => (1 : ℂ) - cutoffSchwartz v := rfl
  rw [he, iteratedDeriv_fun_sub contDiff_const.contDiffAt
    ((cutoffSchwartz.smooth ⊤).of_le (by simp)).contDiffAt]
  apply (norm_sub_le _ _).trans
  have h₁ : ‖iteratedDeriv i (fun _ : ℝ => (1 : ℂ)) v‖ ≤ 1 := by
    cases i <;> simp [iteratedDeriv_const]
  have h₂ : ‖iteratedDeriv i cutoffSchwartz v‖ ≤ SchwartzMap.seminorm ℝ 0 i cutoffSchwartz := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ cutoffSchwartz i v
  have h₃ : SchwartzMap.seminorm ℝ 0 i cutoffSchwartz ≤
      ∑ j ∈ Finset.range (n+1), SchwartzMap.seminorm ℝ 0 j cutoffSchwartz :=
    Finset.single_le_sum (fun j _ => apply_nonneg _ _) (show i ∈ Finset.range (n+1) from
      Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact add_le_add h₁ (h₂.trans h₃)

def tailJet : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g => fun v => complement v * g v
  | n+1, g => deriv (fun v => invSinh v * tailJet n g v)

lemma contDiffOn_tailJet (n : ℕ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiffOn ℝ ∞ (tailJet n g) (Ioi 0) := by
  induction n with
  | zero => exact contDiff_complement.contDiffOn.mul hg
  | succ n ih => exact (contDiffOn_invSinh.mul ih).deriv_of_isOpen isOpen_Ioi (by simp)

lemma tailJet_zero (n : ℕ) (g : ℝ → ℂ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    tailJet n g v = 0 := by
  induction n generalizing v with
  | zero =>
    simp only [tailJet, complement_zero (by rw [abs_of_pos hv.1]; exact hv.2.le), zero_mul]
  | succ n ih =>
    have he : Set.EqOn (fun u => invSinh u * tailJet n g u) (fun _ => 0) (Ioo (0 : ℝ) 1) := by
      intro u hu
      change invSinh u * tailJet n g u = 0
      rw [ih hu, mul_zero]
    have h := he.iteratedDeriv_of_isOpen isOpen_Ioo 1 hv
    simpa only [tailJet, iteratedDeriv_one, deriv_const] using h

lemma hasDerivAt_divided_tail (n : ℕ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => invSinh u * tailJet n g u) (tailJet (n+1) g v) v := by
  exact (((contDiffOn_invSinh.mul (contDiffOn_tailJet n hg)).contDiffAt
    (isOpen_Ioi.mem_nhds hv)).differentiableAt (by simp)).hasDerivAt

lemma exists_tailJet_deriv_bound (n k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ), ContDiffOn ℝ ∞ g (Ioi 0) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ n+k, ∀ v : ℝ, (1/2 : ℝ) ≤ v →
        ‖iteratedDeriv j g v‖ ≤ B * Real.exp (-v/2)) →
      ∀ v : ℝ, (1/2 : ℝ) ≤ v →
        ‖iteratedDeriv k (tailJet n g) v‖ ≤ C * B * Real.exp (-v/2) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨D,hD,hb⟩ := exists_complement_deriv_bound k
    let C : ℝ := 1 + ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*D
    refine ⟨C, by dsimp [C]; positivity, fun g hg B hB hgb v hv => ?_⟩
    have h := norm_iteratedDeriv_mul_le contDiff_complement.contDiffOn hg (by linarith) k
    change ‖iteratedDeriv k (fun u => complement u * g u) v‖ ≤ _
    apply h.trans
    have he : ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*D*(B*Real.exp (-v/2)) =
        (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*D)*B*Real.exp (-v/2) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*D*(B*Real.exp (-v/2)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) v)
          (by positivity)) (hgb (k-i) (by omega) v hv) (norm_nonneg _) (by positivity)
      _ = _ := he
      _ ≤ C*B*Real.exp (-v/2) := by dsimp [C]; gcongr; linarith
  | succ n ih =>
    choose c hc hb using ih
    obtain ⟨D,hD,hDb⟩ := exists_hyperbolic_deriv_bound (k+1)
    let C : ℝ := 1 + ∑ i ∈ Finset.range (k+2), (k+1).choose i * D * c (k+1-i)
    have hC : 0 < C := by
      have hs : 0 ≤ ∑ i ∈ Finset.range (k+2), (k+1).choose i * D * c (k+1-i) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD.le) (hc _).le)
      dsimp [C]
      linarith
    refine ⟨C, hC, fun g hg B hB hgb v hv => ?_⟩
    change ‖iteratedDeriv k (deriv (fun u => invSinh u * tailJet n g u)) v‖ ≤ _
    rw [← iteratedDeriv_succ']
    apply (norm_iteratedDeriv_mul_le contDiffOn_invSinh (contDiffOn_tailJet n hg) (by linarith) (k+1)).trans
    have he : ∑ i ∈ Finset.range (k+2), (k+1).choose i * D *
        (c (k+1-i)*B*Real.exp (-v/2)) =
        (∑ i ∈ Finset.range (k+2), (k+1).choose i * D * c (k+1-i))*B*Real.exp (-v/2) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      _ ≤ ∑ i ∈ Finset.range (k+2), (k+1).choose i * D * (c (k+1-i)*B*Real.exp (-v/2)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ k+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have ht := hb (k+1-i) g hg B hB (fun j hj u hu => hgb j (by omega) u hu) v hv
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hDb i hi' v hv).1 (by positivity)) ht
          (norm_nonneg _) (by positivity)
      _ = _ := he
      _ ≤ C*B*Real.exp (-v/2) := by dsimp [C]; gcongr; linarith

end DirichletWeylBound.CoshTailAmplitudes
