module

public import LeanEval.Ore.Lie.F4.GaussH2Gen
public import LeanEval.Ore.Lie.F4.GaussH2Poly

/-!
# H2′ Lvl A: `Fmat`/`Emat` shift the height weight by exactly one.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag}

/-- The `X¹`-coefficient of every coordinate of `v` vanishes off `Q`. -/
def SupQ (Q : Label τ → Prop) (v : Label τ →₀ ℤ[X]) : Prop :=
  ∀ a, ¬ Q a → (v a).coeff 1 = 0

theorem SupQ.add {Q : Label τ → Prop} {v w : Label τ →₀ ℤ[X]} (hv : SupQ Q v) (hw : SupQ Q w) :
    SupQ Q (v + w) := fun a ha => by
  rw [Finsupp.add_apply, coeff_add, hv a ha, hw a ha, add_zero]

theorem SupQ.sum {Q : Label τ → Prop} {ι : Type*} (s : Finset ι) {f : ι → Label τ →₀ ℤ[X]}
    (h : ∀ i ∈ s, SupQ Q (f i)) : SupQ Q (∑ i ∈ s, f i) := fun a ha => by
  rw [Finsupp.finset_sum_apply, finset_sum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi a ha

theorem SupQ.single (Q : Label τ → Prop) (b : Label τ) : SupQ Q (Finsupp.single b (1 : ℤ[X])) :=
  fun a _ => by
    rw [Finsupp.single_apply]; split_ifs <;> simp [coeff_one]

theorem rootVec_apply_cases (β : Fin τ.rank → ℤ) (a : Label τ) :
    rootVec τ ℤ[X] β a = 0 ∨ (rootVec τ ℤ[X] β a = 1 ∧ ∃ h : IsRoot τ β, a = Sum.inr ⟨β, h⟩) := by
  unfold rootVec
  split_ifs with h
  · rw [Finsupp.single_apply]
    split_ifs with e
    · exact Or.inr ⟨rfl, h, e.symm⟩
    · exact Or.inl rfl
  · exact Or.inl (by simp)

theorem SupQ.smul_root {Q : Label τ → Prop} (p : ℤ[X]) (β : Fin τ.rank → ℤ)
    (h : ∀ h : IsRoot τ β, Q (Sum.inr ⟨β, h⟩) ∨ p.coeff 1 = 0) :
    SupQ Q (p • rootVec τ ℤ[X] β) := fun a ha => by
  rw [Finsupp.smul_apply, smul_eq_mul]
  rcases rootVec_apply_cases β a with h0 | ⟨h1, hr, rfl⟩
  · rw [h0, mul_zero, coeff_zero]
  · rw [h1, mul_one]
    rcases h hr with h | h
    · exact absurd h ha
    · exact h

theorem SupQ.smul_hVec {Q : Label τ → Prop} (p : ℤ[X]) (j : Fin τ.rank)
    (h : Q (Sum.inl j) ∨ p.coeff 1 = 0) : SupQ Q (p • hVec τ ℤ[X] j) := fun a ha => by
  rw [Finsupp.smul_apply, smul_eq_mul]
  unfold hVec
  rw [Finsupp.single_apply]
  split_ifs with e
  · rw [mul_one]
    rcases h with h | h
    · exact absurd (e ▸ h) ha
    · exact h
  · rw [mul_zero, coeff_zero]

theorem coeff_one_natCast_mul_X_pow (n k : ℕ) :
    ((n : ℤ[X]) * X ^ k).coeff 1 = if k = 1 then (n : ℤ) else 0 := by
  rw [← C_eq_natCast, coeff_C_mul, coeff_X_pow]
  by_cases h : k = 1
  · simp [h]
  · simp [h]
    intro e; exact absurd e.symm h

theorem height_sub_single (i : Fin τ.rank) (α : Fin τ.rank → ℤ) (k : ℤ) :
    height (α - k • (Pi.single i 1 : Fin τ.rank → ℤ)) = height α - k := by
  simp [height, Finset.sum_sub_distrib, Pi.single_apply]

theorem height_neg_single (i : Fin τ.rank) : height (-(Pi.single i 1 : Fin τ.rank → ℤ)) = -1 := by
  simp [height]

theorem height_single (i : Fin τ.rank) : height (Pi.single i 1 : Fin τ.rank → ℤ) = 1 := by
  simp [height]

theorem SupQ_yOp (i : Fin τ.rank) (b : Label τ) :
    SupQ (fun a : Label τ => a.weight + 1 = b.weight) (yOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [yOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine SupQ.add (SupQ.single _ _) (SupQ.smul_root _ _ fun h => Or.inl ?_)
    simp [Label.weight, height_neg_single]
  · simp only
    split_ifs with h1 h2
    · exact SupQ.single _ _
    · refine SupQ.add (SupQ.add (SupQ.single _ _) (SupQ.smul_hVec _ _ (Or.inl ?_)))
        (SupQ.smul_root _ _ fun h => Or.inr (by simp))
      simp [Label.weight, h2, height_single]
    · refine SupQ.sum _ fun k hk => SupQ.smul_root _ _ fun h => ?_
      by_cases hk1 : k = 1
      · subst hk1
        left
        have := height_sub_single (τ := τ) i α.1 1
        simp only [one_smul] at this
        simp only [Label.weight, Nat.cast_one, one_smul] at *
        omega
      · right
        rw [coeff_one_natCast_mul_X_pow, if_neg hk1]

theorem SupQ_xOp (i : Fin τ.rank) (b : Label τ) :
    SupQ (fun a : Label τ => a.weight = b.weight + 1) (xOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine SupQ.add (SupQ.single _ _) (SupQ.smul_root _ _ fun h => Or.inl ?_)
    simp [Label.weight, height_single]
  · simp only
    split_ifs with h1 h2
    · exact SupQ.single _ _
    · refine SupQ.add (SupQ.add (SupQ.single _ _) (SupQ.smul_hVec _ _ (Or.inl ?_)))
        (SupQ.smul_root _ _ fun h => Or.inr (by simp))
      simp [Label.weight, h2, height_neg_single]
    · refine SupQ.sum _ fun k hk => SupQ.smul_root _ _ fun h => ?_
      by_cases hk1 : k = 1
      · subst hk1
        left
        have := height_sub_single (τ := τ) i α.1 (-1)
        simp only [neg_smul, sub_neg_eq_add, one_smul, neg_neg] at this
        simp [Label.weight, this]
      · right
        rw [coeff_one_natCast_mul_X_pow, if_neg hk1]

theorem Fmat_shift_label {K : Type} [Field K] {i : Fin τ.rank} {s c : Fin (nLab τ)}
    (h : Fmat τ K i s c ≠ 0) : ((posEquiv τ).symm s).weight + 1 = ((posEquiv τ).symm c).weight := by
  by_contra hne
  apply h
  have := SupQ_yOp i ((posEquiv τ).symm c) ((posEquiv τ).symm s) hne
  have e : (Ay τ i s c).coeff 1 = 0 := by
    have h2 : Ay τ i s c = yOp τ ℤ[X] i X (Finsupp.single ((posEquiv τ).symm c) 1) ((posEquiv τ).symm s) := by
      change natMat τ ℤ[X] (yOp τ ℤ[X] i X) s c = _
      rw [natMat_apply]
    rw [h2]; exact this
  simp [Fmat, e]

theorem Emat_shift_label {K : Type} [Field K] {i : Fin τ.rank} {s c : Fin (nLab τ)}
    (h : Emat τ K i s c ≠ 0) : ((posEquiv τ).symm s).weight = ((posEquiv τ).symm c).weight + 1 := by
  by_contra hne
  apply h
  have := SupQ_xOp i ((posEquiv τ).symm c) ((posEquiv τ).symm s) hne
  have e : (Ax τ i s c).coeff 1 = 0 := by
    have h2 : Ax τ i s c = xOp τ ℤ[X] i X (Finsupp.single ((posEquiv τ).symm c) 1) ((posEquiv τ).symm s) := by
      change natMat τ ℤ[X] (xOp τ ℤ[X] i X) s c = _
      rw [natMat_apply]
    rw [h2]; exact this
  simp [Emat, e]

end CFSG.LeanEval.Ore.Chev
