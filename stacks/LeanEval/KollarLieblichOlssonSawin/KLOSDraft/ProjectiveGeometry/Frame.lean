module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Transfer

set_option maxSynthPendingDepth 3

/-!
# Normalizing the image of a basis
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

lemma li3_of_linearIndependent {ι : Type*} {e : ι → V} (h : LinearIndependent K e) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : LI3 K (e i) (e j) (e k) := by
  have hinj : Function.Injective ![i, j, k] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have h' := h.comp ![i, j, k] hinj
  rw [Fintype.linearIndependent_iff] at h'
  intro a b c hh
  have := h' ![a, b, c] (by simpa [Fin.sum_univ_three] using hh)
  exact ⟨this 0, this 1, this 2⟩

variable {f : Projectivization K V ≃ Projectivization L W}

lemma Frame3.of_normalized {ι : Type*} {e : ι → V} (h : LinearIndependent K e) {e' : ι → W}
    (h1 : ∀ i, Corr f (e i) (e' i)) (h2 : ∀ i j, i ≠ j → Corr f (e i + e j) (e' i + e' j))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Frame3 f (e i) (e j) (e k) (e' i) (e' j) (e' k) :=
  ⟨li3_of_linearIndependent h hij hik hjk, h1 i, h1 j, h1 k, h2 i j hij, h2 i k hik, h2 j k hjk⟩

lemma li2_of_linearIndependent {ι : Type*} {e : ι → V} (h : LinearIndependent K e) {i j : ι}
    (hij : i ≠ j) : LI2 K (e i) (e j) := by
  have hinj : Function.Injective ![i, j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have h' := h.comp ![i, j] hinj
  rw [Fintype.linearIndependent_iff] at h'
  intro a b hh
  have := h' ![a, b] (by simpa [Fin.sum_univ_two] using hh)
  exact ⟨this 0, this 1⟩

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

/-- The images of an independent family can be rescaled so that also the images of the sums of
two members are the sums of images. -/
lemma exists_normalized {ι : Type*} {e : ι → V} (h : LinearIndependent K e) (i0 : ι) :
    ∃ e' : ι → W, (∀ i, Corr f (e i) (e' i)) ∧
      ∀ i j, i ≠ j → Corr f (e i + e j) (e' i + e' j) := by
  classical
  choose r hr using fun i => corr_exists f (h.ne_zero i)
  have key : ∀ i, i ≠ i0 → ∃ c : L, c ≠ 0 ∧ Corr f (e i0 + e i) (r i0 + c • r i) := by
    intro i hi
    have hli : LI2 K (e i0) (e i) := li2_of_linearIndependent h (Ne.symm hi)
    have hx : e i0 + e i ≠ 0 := by
      intro h0
      have := hli 1 1 (by simpa using h0)
      simp at this
    obtain ⟨α, β, hc, hα, hβ⟩ := Corr.linePar hf (hr i0) (hr i) hli hx
      (a := 1) (b := 1) (by module)
    have hα' := hα one_ne_zero
    have hβ' := hβ one_ne_zero
    refine ⟨α⁻¹ * β, mul_ne_zero (inv_ne_zero hα') hβ', ?_⟩
    have := hc.smul_right (inv_ne_zero hα')
    rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα', one_smul] at this
  let c : ι → L := fun i => if hi : i = i0 then 1 else Classical.choose (key i hi)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i
    by_cases hi : i = i0
    · simp [c, hi]
    · simp only [c, hi, dite_false]; exact (Classical.choose_spec (key i hi)).1
  have hc : ∀ i, i ≠ i0 → Corr f (e i0 + e i) (r i0 + c i • r i) := by
    intro i hi
    simp only [c, hi, dite_false]; exact (Classical.choose_spec (key i hi)).2
  have hc1 : c i0 = 1 := by simp [c]
  refine ⟨fun i => c i • r i, fun i => (hr i).smul_right (hc0 i), ?_⟩
  have hsingle : ∀ i, Corr f (e i) (c i • r i) := fun i => (hr i).smul_right (hc0 i)
  have h0 : ∀ j, j ≠ i0 → Corr f (e i0 + e j) (c i0 • r i0 + c j • r j) := by
    intro j hj
    rw [hc1, one_smul]; exact hc j hj
  intro i j hij
  by_cases hi : i = i0
  · subst hi; exact h0 j (Ne.symm hij)
  by_cases hj : j = i0
  · subst hj
    rw [add_comm, add_comm (c i • r i)]
    exact h0 i hi
  have li := li3_of_linearIndependent h (Ne.symm hi) (Ne.symm hj) hij
  have li' : LI3 L (c i0 • r i0) (c i • r i) (c j • r j) :=
    (hsingle i0).li3 hf (hsingle i) (hsingle j) li
  have hT : Corr f (e i0 + e i + e j) (c i0 • r i0 + c i • r i + c j • r j) := by
    refine Corr.engine hf (p1 := e i0 + e i) (p2 := e j) (p3 := e i0 + e j) (p4 := e i)
      (q1 := c i0 • r i0 + c i • r i) (q2 := c j • r j) (q3 := c i0 • r i0 + c j • r j)
      (q4 := c i • r i) (h0 i hi) (hsingle j) (h0 j hj) (hsingle i)
      (li.li2_of 1 1 0 0 0 1 (by module) (by module) (by norm_num))
      (li.li2_of 1 0 1 0 1 0 (by module) (by module) (by norm_num))
      (li.ne_of 1 1 1 (by module) (by norm_num))
      (li'.ne_of 1 1 1 (by module) (by norm_num))
      (a := 1) (b := 1) (c := 1) (d := 1) (by module) (by module)
      (a' := 1) (b' := 1) (c' := 1) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of 1 1 0 0 0 1 1 0 1 (by module) (by module) (by module) (by norm_num)))
  refine Corr.engine hf (p1 := e i0 + e i + e j) (p2 := e i0) (p3 := e i) (p4 := e j)
    (q1 := c i0 • r i0 + c i • r i + c j • r j) (q2 := c i0 • r i0) (q3 := c i • r i)
    (q4 := c j • r j) hT (hsingle i0) (hsingle i) (hsingle j)
    (li.li2_of 1 1 1 1 0 0 (by module) (by module) (by norm_num))
    (li.li2_of 0 1 0 0 0 1 (by module) (by module) (by norm_num))
    (li.ne_of 0 1 1 (by module) (by norm_num))
    (li'.ne_of 0 1 1 (by module) (by norm_num))
    (a := 1) (b := -1) (c := 1) (d := 1) (by module) (by module)
    (a' := 1) (b' := -1) (c' := 1) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of 1 1 1 1 0 0 0 1 0 (by module) (by module) (by module) (by norm_num)))

end

end KLOS

end
