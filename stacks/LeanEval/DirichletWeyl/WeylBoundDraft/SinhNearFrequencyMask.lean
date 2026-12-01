module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SinhNearFrequencyMask
open Complex Real Set
open scoped ContDiff

/-- Genuine smooth cutoff in the three actual normalized spatial frequencies. -/
def mask (L : ℝ) (m : Fin 3→ℝ) : ℂ := ∏i,ShortSmallCutoff.cutoff (m i/L)

lemma smooth (L : ℝ) : ContDiff ℝ ∞ (mask L) := by
  apply contDiff_prod
  intro i _
  exact ShortSmallCutoff.smooth.comp ((contDiff_apply ℝ (fun _ => ℝ) i).div_const L)

lemma norm_le_one (L : ℝ) (m : Fin 3→ℝ) : ‖mask L m‖≤1 := by
  rw [mask,norm_prod]
  exact Finset.prod_le_one₀ (fun i _=>norm_nonneg _) (fun i _=>ShortSmallCutoff.norm_le_one _)

/-- Both cutoff and complement are genuine nonnegative masks of size at most one. -/
lemma norm_complement_le_one (L : ℝ) (m : Fin 3→ℝ) : ‖1-mask L m‖≤1 := by
  have h0 : 0≤∏i : Fin 3,ShortSmallCutoff.bump (m i/L) := Finset.prod_nonneg (fun i _=>ShortSmallCutoff.bump.nonneg)
  have h1 : (∏i : Fin 3,ShortSmallCutoff.bump (m i/L))≤1 :=
    Finset.prod_le_one₀ (fun i _=>ShortSmallCutoff.bump.nonneg) (fun i _=>ShortSmallCutoff.bump.le_one)
  have he : mask L m=((∏i : Fin 3,ShortSmallCutoff.bump (m i/L):ℝ):ℂ) := by
    simp only [mask,ShortSmallCutoff.cutoff,Complex.ofReal_prod]
  rw [he,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

lemma one {L : ℝ} (hL : 0<L) {m : Fin 3→ℝ} (hm : ∀i,|m i|≤L) : mask L m=1 := by
  apply Finset.prod_eq_one
  intro i _
  apply ShortSmallCutoff.one
  rw [abs_div,abs_of_pos hL]
  exact (div_le_one hL).mpr (hm i)

lemma zero {L : ℝ} (hL : 0<L) {m : Fin 3→ℝ} (hm : ∃i,2 * L < |m i|) : mask L m=0 := by
  obtain ⟨i,hi⟩ := hm
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_contra hn
  have h := abs_le.mpr (ShortSmallCutoff.support_subset hn)
  rw [abs_div,abs_of_pos hL] at h
  have hh := (div_le_iff₀ hL).mp h
  linarith

lemma exists_large_of_complement_ne_zero {L : ℝ} (hL : 0<L) {m : Fin 3→ℝ}
    (hm : 1-mask L m≠0) : ∃i,L≤|m i| := by
  classical
  by_contra hn
  have hsmall : ∀i,|m i|≤L := fun i=>(lt_of_not_ge (fun h=>hn ⟨i,h⟩)).le
  exact hm (by rw [one hL hsmall,sub_self])
end DirichletWeylBound.SinhNearFrequencyMask
