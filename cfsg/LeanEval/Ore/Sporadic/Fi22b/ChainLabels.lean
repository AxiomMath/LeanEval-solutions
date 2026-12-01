module

public import LeanEval.Ore.Sporadic.Fi22b.Tree
public import LeanEval.Ore.Sporadic.Fi22b.LabelT

/-!
# `Fi22`: point labels are invariant along the stabiliser chain

Lifts the finite check `tOK` (point labels are fixed by each strong generator fixing the first
`j` base points) to the statement `tlab_inv_fi22`: every element of `Fi22` fixing the first `j`
base points preserves the level-`j` point labels.  Route: Schreier–Sims chain certificate.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor

/-- Every strong generator of the `Fi22` chain is one of the 19 tabulated permutations. -/
theorem strong_perm : ∀ s ∈ fi22Chain.strong.toList, ∃ k < 19, s = permOfArr 3510 fi22StrongArrs[k]! := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  have hi19 : i < 19 := by
    have : fi22Chain.strongCount = 19 := rfl
    simpa [this] using hi
  refine ⟨i, hi19, ?_⟩
  rw [Vector.getElem_toList]
  have := fi22Chain_strong_get ⟨i, hi19⟩
  rw [show fi22Chain.strong[i] = fi22Chain.strong.get ⟨i, hi19⟩ from rfl, this, fi22StrongPerm,
    fi22StrongArrs_get hi19]

/-- Label invariance for a permutation. -/
def LabInv (j : ℕ) (σ : P) : Prop := ∀ p < 3510, tlab LTf j (app σ p) = tlab LTf j p

theorem labInv_mul {j : ℕ} {σ τ : P} (h1 : LabInv j σ) (h2 : LabInv j τ) : LabInv j (σ * τ) :=
  fun p hp => by rw [app_mul, h1 _ (app_lt _ hp), h2 p hp]

theorem labInv_inv {j : ℕ} {σ : P} (h : LabInv j σ) : LabInv j σ⁻¹ := fun p hp => by
  have := h (app σ⁻¹ p) (app_lt _ hp)
  rw [app_app_inv] at this
  exact this.symm

theorem labInv_one (j : ℕ) : LabInv j 1 := fun p hp => by simp [app_one]

/-- Level-`j` generators of the chain preserve the level-`j` labels. -/
theorem labInv_gen (j : ℕ) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (s : P)
    (hs : s ∈ fi22Chain.levelGenerators j) : LabInv j s := by
  rw [RawSchreierDatum.mem_levelGenerators_iff] at hs
  obtain ⟨hstrong, hfixb⟩ := hs
  obtain ⟨k, hk, rfl⟩ := strong_perm s hstrong
  have hfix : ∀ m < j, app (permOfArr 3510 fi22StrongArrs[k]!) (bpL m) = bpL m :=
    (fixes_iff j hj6 _).1 hfixb
  have hpr := (prep_PS Fi22X.bindsP Fi22X.permP hk).1
  have hfix' : fixB k j = true := by
    unfold fixB
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro m hm
    have h1 : dg (Fi22PC.S k) (bpL m) = app (permOfArr 3510 fi22StrongArrs[k]!) (bpL m) :=
      dg_pr hpr (bpL_lt m (by omega))
    show dg (Fi22PC.S k) (bpL m) = bpL m
    rw [h1]; exact hfix m hm
  intro p hp
  have h := tOK_true
  unfold tOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h k hk j (by omega) with (h | h) | h
  · omega
  · rw [hfix'] at h; exact absurd h (by simp)
  · unfold tB at h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have := h p hp
    rwa [dg_pr hpr hp] at this

/-- The whole level-`j` stabiliser of the chain preserves the level-`j` labels. -/
theorem labInv_level (j : ℕ) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    ∀ σ ∈ fi22Chain.levelSubgroup j, LabInv j σ := by
  intro σ hσ
  unfold RawSchreierDatum.levelSubgroup at hσ
  refine Subgroup.closure_induction (p := fun σ _ => LabInv j σ) ?_ (labInv_one j) ?_ ?_ hσ
  · intro s hs; exact labInv_gen j hj1 hj6 s hs
  · intro a b _ _ ha hb; exact labInv_mul ha hb
  · intro a _ ha; exact labInv_inv ha

/-- Elements of `fi22P` fixing the first `j` base points preserve the level-`j` labels. -/
theorem tlab_inv_fi22 (j : ℕ) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    ∀ σ ∈ fi22P, (∀ m < j, app σ (bpL m) = bpL m) → ∀ p < 3510,
      tlab LTf j (app σ p) = tlab LTf j p := by
  intro σ hσ hfix
  exact labInv_level j hj1 hj6 σ ((mem_level_iff j hj6 σ).2 ⟨hσ, hfix⟩)

end CFSG.LeanEval.Ore.Fi22S
