module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.LocalLink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Frame

set_option maxSynthPendingDepth 3

/-!
# Normalizing the image of a generic basis (local version)
-/

@[expose] public noncomputable section

universe u u' v v'

namespace KLOS

open Projectivization Module

variable {k₁ : Type u} {k₂ : Type u'} {V₁ : Type v} {V₂ : Type v'} [Field k₁] [Field k₂]
  [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
  {φ : Projectivization k₁ V₁ → Projectivization k₂ V₂} {L : Set (Submodule k₁ V₁)}

/-- The lines needed to normalise the image of a family `e`. -/
structure NormLines (L : Set (Submodule k₁ V₁)) {ι : Type*} (e : ι → V₁) : Prop where
  g2 : ∀ i j, i ≠ j → GoodPair L (e i) (e j)
  g21 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → GoodPair L (e i + e j) (e k)
  g12 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → GoodPair L (e i) (e j + e k)

lemma exists_normalized_loc (D : LineData φ L) {ι : Type*} {e : ι → V₁}
    (h : LinearIndependent k₁ e) (N : NormLines L e) (i0 : ι) :
    ∃ e' : ι → V₂, (∀ i, Corr φ (e i) (e' i)) ∧
      ∀ i j, i ≠ j → Corr φ (e i + e j) (e' i + e' j) := by
  classical
  choose r hr using fun i => (⟨(φ (Projectivization.mk k₁ (e i) (h.ne_zero i))).rep,
    h.ne_zero i, rep_nonzero _, (mk_rep _).symm⟩ : ∃ w, Corr φ (e i) w)
  have key : ∀ i, i ≠ i0 → ∃ c : k₂, c ≠ 0 ∧ Corr φ (e i0 + e i) (r i0 + c • r i) := by
    intro i hi
    have hli : LI2 k₁ (e i0) (e i) := li2_of_linearIndependent h (Ne.symm hi)
    have hx : e i0 + e i ≠ 0 := by
      intro h0
      have := hli 1 1 (by simpa using h0)
      simp at this
    obtain ⟨α, β, hc, hα, hβ⟩ := D.linePar (N.g2 i0 i (Ne.symm hi)) (hr i0) (hr i) hx
      (a := 1) (b := 1) (by module)
    have hα' := hα one_ne_zero
    have hβ' := hβ one_ne_zero
    refine ⟨α⁻¹ * β, mul_ne_zero (inv_ne_zero hα') hβ', ?_⟩
    have := hc.smul_right (inv_ne_zero hα')
    rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα', one_smul] at this
  let c : ι → k₂ := fun i => if hi : i = i0 then 1 else Classical.choose (key i hi)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i
    by_cases hi : i = i0
    · simp [c, hi]
    · simp only [c, hi, dite_false]; exact (Classical.choose_spec (key i hi)).1
  have hc : ∀ i, i ≠ i0 → Corr φ (e i0 + e i) (r i0 + c i • r i) := by
    intro i hi
    simp only [c, hi, dite_false]; exact (Classical.choose_spec (key i hi)).2
  have hc1 : c i0 = 1 := by simp [c]
  refine ⟨fun i => c i • r i, fun i => (hr i).smul_right (hc0 i), ?_⟩
  have hsingle : ∀ i, Corr φ (e i) (c i • r i) := fun i => (hr i).smul_right (hc0 i)
  have h0 : ∀ j, j ≠ i0 → Corr φ (e i0 + e j) (c i0 • r i0 + c j • r j) := by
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
  have li' : LI3 k₂ (c i0 • r i0) (c i • r i) (c j • r j) :=
    D.li3 (N.g2 i0 i (Ne.symm hi)) (hsingle i0) (hsingle i) (hsingle j) li
  have hT : Corr φ (e i0 + e i + e j) (c i0 • r i0 + c i • r i + c j • r j) := by
    refine D.engine (h0 i hi) (hsingle j) (h0 j hj) (hsingle i)
      (N.g21 i0 i j (Ne.symm hi) (Ne.symm hj) hij)
      (N.g21 i0 j i (Ne.symm hj) (Ne.symm hi) (Ne.symm hij))
      (li.ne_of 1 1 1 (by module) (by norm_num))
      (li'.ne_of 1 1 1 (by module) (by norm_num))
      (a := 1) (b := 1) (c := 1) (d := 1) (by module) (by module)
      (a' := 1) (b' := 1) (c' := 1) (d' := 1) (by module) (by module)
      (Or.inl (li.li3_of 1 1 0 0 0 1 1 0 1 (by module) (by module) (by module) (by norm_num)))
  have g1 : GoodPair L (e i0 + e i + e j) (e i0) := by
    have g := N.g12 i0 i j (Ne.symm hi) (Ne.symm hj) hij
    refine g.of_mem_span (x := e i0 + e i + e j) (y := e i0) ?_ ?_ ?_
    · exact mem_span_pair_iff.2 ⟨1, 1, by module⟩
    · exact mem_span_pair_iff.2 ⟨1, 0, by module⟩
    · exact li.li2_of 1 1 1 1 0 0 (by module) (by module) (by norm_num)
  refine D.engine hT (hsingle i0) (hsingle i) (hsingle j) g1 (N.g2 i j hij)
    (li.ne_of 0 1 1 (by module) (by norm_num))
    (li'.ne_of 0 1 1 (by module) (by norm_num))
    (a := 1) (b := -1) (c := 1) (d := 1) (by module) (by module)
    (a' := 1) (b' := -1) (c' := 1) (d' := 1) (by module) (by module)
    (Or.inl (li.li3_of 1 1 1 1 0 0 0 1 0 (by module) (by module) (by module) (by norm_num)))

end KLOS

end
