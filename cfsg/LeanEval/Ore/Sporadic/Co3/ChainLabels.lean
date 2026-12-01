module

public import LeanEval.Ore.Sporadic.Co3.Chain
public import LeanEval.Ore.Sporadic.Co3.LabelDefs
public import LeanEval.Ore.Sporadic.Co3.LabelP1
public import LeanEval.Ore.Sporadic.Co3.LabelP2
public import LeanEval.Ore.Sporadic.Co3.LabelP3

/-! # Co₃: label invariance along the stabiliser chain

Proves that the point/pair labels `tlab`, `plab` of the 276-point Co₃ model are invariant under every strong generator of the Schreier–Sims chain fixing the first `j` base points; this feeds the orbit-labelling arguments of the class certificate.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3 CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb
  CFSG.KC.Enum CertificateChecks.KernelSpor.Co3C

theorem strong_perm : ∀ s ∈ co3Chain.strong.toList, ∃ k < 14, s = co3StrongPerm k := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  have hi14 : i < 14 := by
    have : co3Chain.strongCount = 14 := by
      change co3ChainArrs.size = 14
      exact co3ChainArrs_size
    have h2 : i < co3Chain.strongCount := by simpa using hi
    omega
  refine ⟨i, hi14, ?_⟩
  have h2 : i < co3ChainArrs.size := by rw [co3ChainArrs_size]; exact hi14
  rw [Vector.getElem_toList]
  simp [co3Chain, RawSchreierDatum.ofArrays, co3StrongPerm, getElem!_pos co3ChainArrs i h2]

/-- Label invariance for a permutation. -/
def LabInv (j : ℕ) (σ : P) : Prop :=
  (∀ p < 276, tlab LTf j (app σ p) = tlab LTf j p) ∧
  (j ≤ 3 → ∀ p q, p < 276 → q < 276 → plab LPf j (app σ p) (app σ q) = plab LPf j p q)

theorem labInv_mul {j : ℕ} {σ τ : P} (h1 : LabInv j σ) (h2 : LabInv j τ) : LabInv j (σ * τ) := by
  refine ⟨fun p hp => ?_, fun hj p q hp hq => ?_⟩
  · rw [app_mul, h1.1 _ (app_lt _ hp), h2.1 p hp]
  · rw [app_mul, app_mul, h1.2 hj _ _ (app_lt _ hp) (app_lt _ hq), h2.2 hj p q hp hq]

theorem labInv_inv {j : ℕ} {σ : P} (h : LabInv j σ) : LabInv j σ⁻¹ := by
  refine ⟨fun p hp => ?_, fun hj p q hp hq => ?_⟩
  · have := h.1 (app σ⁻¹ p) (app_lt _ hp)
    rw [app_app_inv] at this
    exact this.symm
  · have := h.2 hj (app σ⁻¹ p) (app σ⁻¹ q) (app_lt _ hp) (app_lt _ hq)
    rw [app_app_inv, app_app_inv] at this
    exact this.symm

theorem labInv_one (j : ℕ) : LabInv j 1 := by
  refine ⟨fun p hp => ?_, fun hj p q hp hq => ?_⟩ <;> simp [app_one]

theorem pOK_of (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) : pOK j = true := by
  interval_cases j
  exacts [pOK_1, pOK_2, pOK_3]

theorem labInv_gen (j : ℕ) (hj1 : 1 ≤ j) (hj7 : j ≤ 7) (s : P)
    (hs : s ∈ co3Chain.levelGenerators j) : LabInv j s := by
  rw [RawSchreierDatum.mem_levelGenerators_iff] at hs
  obtain ⟨hstrong, hfixb⟩ := hs
  obtain ⟨k, hk, rfl⟩ := strong_perm s hstrong
  have hfix : ∀ m < j, app (co3StrongPerm k) m = m := (fixes_iff j hj7 _).1 hfixb
  have hpr := (prep_gen k hk).1
  have hfix' : fixB k j = true := by
    unfold fixB
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro m hm
    rw [dg_pr hpr (by omega)]; exact hfix m hm
  refine ⟨fun p hp' => ?_, fun hj3 p q hp' hq' => ?_⟩
  · have h := tOK_true
    unfold tOK at h
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h k hk j (by omega) with h | h
    · rw [hfix'] at h; exact absurd h (by simp)
    · unfold tB at h
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
      have := h p hp'
      rwa [dg_pr hpr hp'] at this
  · have h := pOK_of j hj1 hj3
    unfold pOK at h
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h k hk with h | h
    · rw [hfix'] at h; exact absurd h (by simp)
    · unfold pB at h
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
      have := h p hp' q hq'
      rwa [dg_pr hpr hp', dg_pr hpr hq'] at this

theorem labInv_level (j : ℕ) (hj1 : 1 ≤ j) (hj7 : j ≤ 7) :
    ∀ σ ∈ co3Chain.levelSubgroup j, LabInv j σ := by
  intro σ hσ
  unfold RawSchreierDatum.levelSubgroup at hσ
  refine Subgroup.closure_induction (p := fun σ _ => LabInv j σ) ?_ (labInv_one j) ?_ ?_ hσ
  · intro s hs; exact labInv_gen j hj1 hj7 s hs
  · intro a b _ _ ha hb; exact labInv_mul ha hb
  · intro a _ ha; exact labInv_inv ha

theorem tlab_inv_co3 (j : ℕ) (hj1 : 1 ≤ j) (hj7 : j ≤ 7) :
    ∀ σ ∈ co3P, (∀ m < j, app σ m = m) → ∀ p < 276, tlab LTf j (app σ p) = tlab LTf j p := by
  intro σ hσ hfix
  exact (labInv_level j hj1 hj7 σ ((mem_level_iff j hj7 σ).2 ⟨hσ, hfix⟩)).1

theorem plab_inv_co3 (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    ∀ σ ∈ co3P, (∀ m < j, app σ m = m) → ∀ p q, p < 276 → q < 276 →
      plab LPf j (app σ p) (app σ q) = plab LPf j p q := by
  intro σ hσ hfix
  exact (labInv_level j hj1 (by omega) σ ((mem_level_iff j (by omega) σ).2 ⟨hσ, hfix⟩)).2 hj3

end CFSG.LeanEval.Ore.Co3S
