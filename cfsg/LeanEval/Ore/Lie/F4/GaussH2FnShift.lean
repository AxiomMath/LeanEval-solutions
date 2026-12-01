module

public import LeanEval.Ore.Lie.F4.GaussH2Lvl
public import LeanEval.Ore.Lie.F4.GaussH2Poly

/-!
# H2′ char-free: divided powers `Fn j n` of `y_j(X)` (coefficient of `X^n`), and their height shift.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Divided power `F_j^{(n)}`: the `X^n`-coefficient of the universal `y_j(X)` matrix. -/
@[expose] def Fn (τ : Tag) (K : Type) [Field K] (j : Fin τ.rank) (n : ℕ) :
    Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
  fun a b => (((Ay τ j a b).coeff n : ℤ) : K)

/-- Divided power of `x_j(X)`. -/
@[expose] def En (τ : Tag) (K : Type) [Field K] (j : Fin τ.rank) (n : ℕ) :
    Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
  fun a b => (((AxP τ j a b).coeff n : ℤ) : K)

theorem Fn_one (j : Fin τ.rank) : Fn τ K j 1 = Fmat τ K j := rfl

theorem En_one (j : Fin τ.rank) : En τ K j 1 = Emat τ K j := rfl

theorem Fn_zero (j : Fin τ.rank) : Fn τ K j 0 = 1 := by
  ext a b; rw [Matrix.one_apply]; exact Ay_coeff_zero j a b

theorem En_zero (j : Fin τ.rank) : En τ K j 0 = 1 := by
  ext a b; rw [Matrix.one_apply]; exact Ax_coeff_zero j a b

/-- The `X^n`-coefficient of every coordinate of `v` vanishes off `Q`. -/
def SupN (n : ℕ) (Q : Label τ → Prop) (v : Label τ →₀ ℤ[X]) : Prop :=
  ∀ a, ¬ Q a → (v a).coeff n = 0

theorem SupN.add {n : ℕ} {Q : Label τ → Prop} {v w : Label τ →₀ ℤ[X]} (hv : SupN n Q v)
    (hw : SupN n Q w) : SupN n Q (v + w) := fun a ha => by
  rw [Finsupp.add_apply, coeff_add, hv a ha, hw a ha, add_zero]

theorem SupN.sum {n : ℕ} {Q : Label τ → Prop} {ι : Type*} (s : Finset ι)
    {f : ι → Label τ →₀ ℤ[X]} (h : ∀ i ∈ s, SupN n Q (f i)) : SupN n Q (∑ i ∈ s, f i) :=
  fun a ha => by
    rw [Finsupp.finset_sum_apply, finset_sum_coeff]
    exact Finset.sum_eq_zero fun i hi => h i hi a ha

theorem SupN.single {n : ℕ} (Q : Label τ → Prop) (b : Label τ) (hb : Q b ∨ n ≠ 0) :
    SupN n Q (Finsupp.single b (1 : ℤ[X])) := fun a ha => by
  rw [Finsupp.single_apply]
  split_ifs with e
  · subst e
    have : n ≠ 0 := hb.resolve_left ha
    simp [coeff_one, this, eq_comm]
  · simp

theorem SupN.smul_root {n : ℕ} {Q : Label τ → Prop} (p : ℤ[X]) (β : Fin τ.rank → ℤ)
    (h : ∀ h : IsRoot τ β, Q (Sum.inr ⟨β, h⟩) ∨ p.coeff n = 0) :
    SupN n Q (p • rootVec τ ℤ[X] β) := fun a ha => by
  rw [Finsupp.smul_apply, smul_eq_mul]
  rcases rootVec_apply_cases β a with h0 | ⟨h1, hr, rfl⟩
  · rw [h0, mul_zero, coeff_zero]
  · rw [h1, mul_one]
    rcases h hr with h | h
    · exact absurd h ha
    · exact h

theorem SupN.smul_hVec {n : ℕ} {Q : Label τ → Prop} (p : ℤ[X]) (j : Fin τ.rank)
    (h : Q (Sum.inl j) ∨ p.coeff n = 0) : SupN n Q (p • hVec τ ℤ[X] j) := fun a ha => by
  rw [Finsupp.smul_apply, smul_eq_mul]
  unfold hVec
  rw [Finsupp.single_apply]
  split_ifs with e
  · rw [mul_one]
    rcases h with h | h
    · exact absurd (e ▸ h) ha
    · exact h
  · rw [mul_zero, coeff_zero]

theorem coeff_natCast_mul_X_pow' (c k n : ℕ) :
    (((c : ℤ[X]) * X ^ k).coeff n) = if n = k then (c : ℤ) else 0 := by
  rw [← C_eq_natCast, coeff_C_mul, coeff_X_pow]
  by_cases h : n = k <;> simp [h]

theorem coeff_X_pow_eq (k n : ℕ) : ((X : ℤ[X]) ^ k).coeff n = if n = k then 1 else 0 := by
  rw [coeff_X_pow]

theorem SupN_yOp (n : ℕ) (i : Fin τ.rank) (b : Label τ) :
    SupN n (fun a : Label τ => a.weight + n = b.weight) (yOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [yOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine SupN.add (SupN.single _ _ ?_) (SupN.smul_root _ _ fun h => ?_)
    · by_cases hn : n = 0
      · left; simp [hn]
      · right; exact hn
    · by_cases hn : n = 1
      · left; subst hn; simp [Label.weight, height_neg_single]
      · right
        have := coeff_natCast_mul_X_pow' (τ.cartan j i).natAbs 1 n
        simp only [pow_one] at this
        exact this.trans (if_neg hn)
  · simp only
    split_ifs with h1 h2
    · refine SupN.single _ _ ?_
      by_cases hn : n = 0
      · left; simp [hn]
      · right; exact hn
    · refine SupN.add (SupN.add (SupN.single _ _ ?_) (SupN.smul_hVec _ _ ?_))
        (SupN.smul_root _ _ fun h => ?_)
      · by_cases hn : n = 0
        · left; simp [hn]
        · right; exact hn
      · by_cases hn : n = 1
        · left; subst hn; simp [Label.weight, h2, height_single]
        · right; simp [coeff_X, hn, eq_comm]
      · by_cases hn : n = 2
        · left; subst hn; simp [Label.weight, h2, height_neg_single, height_single]
        · right; simp [coeff_X_pow, hn]
    · refine SupN.sum _ fun k hk => SupN.smul_root _ _ fun h => ?_
      by_cases hk1 : k = n
      · subst hk1
        left
        have := height_sub_single (τ := τ) i α.1 k
        simp only [Label.weight, nsmul_eq_mul]
        omega
      · right
        rw [coeff_natCast_mul_X_pow', if_neg (Ne.symm hk1)]

theorem SupN_xOp (n : ℕ) (i : Fin τ.rank) (b : Label τ) :
    SupN n (fun a : Label τ => a.weight = b.weight + n) (xOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine SupN.add (SupN.single _ _ ?_) (SupN.smul_root _ _ fun h => ?_)
    · by_cases hn : n = 0
      · left; simp [hn]
      · right; exact hn
    · by_cases hn : n = 1
      · left; subst hn; simp [Label.weight, height_single]
      · right
        have := coeff_natCast_mul_X_pow' (τ.cartan j i).natAbs 1 n
        simp only [pow_one] at this
        exact this.trans (if_neg hn)
  · simp only
    split_ifs with h1 h2
    · refine SupN.single _ _ ?_
      by_cases hn : n = 0
      · left; simp [hn]
      · right; exact hn
    · refine SupN.add (SupN.add (SupN.single _ _ ?_) (SupN.smul_hVec _ _ ?_))
        (SupN.smul_root _ _ fun h => ?_)
      · by_cases hn : n = 0
        · left; simp [hn]
        · right; exact hn
      · by_cases hn : n = 1
        · left; subst hn; simp [Label.weight, h2, height_neg_single]
        · right; simp [coeff_X, hn, eq_comm]
      · by_cases hn : n = 2
        · left; subst hn; simp [Label.weight, h2, height_neg_single, height_single]
        · right; simp [coeff_X_pow, hn]
    · refine SupN.sum _ fun k hk => SupN.smul_root _ _ fun h => ?_
      by_cases hk1 : k = n
      · subst hk1
        left
        have := height_sub_single (τ := τ) i α.1 (-(k : ℤ))
        simp only [neg_smul, sub_neg_eq_add, neg_neg] at this
        simp only [Label.weight]
        omega
      · right
        rw [coeff_natCast_mul_X_pow', if_neg (Ne.symm hk1)]

theorem Fn_shift {i : Fin τ.rank} {n : ℕ} {s c : Fin (nLab τ)} (h : Fn τ K i n s c ≠ 0) :
    wtF τ s + n = wtF τ c := by
  by_contra hne
  apply h
  have := SupN_yOp n i ((posEquiv τ).symm c) ((posEquiv τ).symm s) hne
  have h2 : Ay τ i s c = yOp τ ℤ[X] i X (Finsupp.single ((posEquiv τ).symm c) 1) ((posEquiv τ).symm s) := by
    change natMat τ ℤ[X] (yOp τ ℤ[X] i X) s c = _
    rw [natMat_apply]
  simp [Fn, h2, this]

theorem En_shift {i : Fin τ.rank} {n : ℕ} {s c : Fin (nLab τ)} (h : En τ K i n s c ≠ 0) :
    wtF τ s = wtF τ c + n := by
  by_contra hne
  apply h
  have := SupN_xOp n i ((posEquiv τ).symm c) ((posEquiv τ).symm s) hne
  have h2 : AxP τ i s c = xOp τ ℤ[X] i X (Finsupp.single ((posEquiv τ).symm c) 1) ((posEquiv τ).symm s) := by
    change natMat τ ℤ[X] (xOp τ ℤ[X] i X) s c = _
    rw [natMat_apply]
  simp [En, h2, this]

end CFSG.LeanEval.Ore.Chev
