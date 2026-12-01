module

public import LeanEval.Ore.Lie.F4.GaussSupp2
public import LeanEval.Ore.Lie.F4.GaussH2GenE

/-!
# Nonvanishing of `F_j`, `E_j` entries and single-term commutator lemmas on labels.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem Fmat_lab (j : Fin τ.rank) (ρ γ : Label τ) :
    Fmat τ K j (posEquiv τ ρ) (posEquiv τ γ) = infF τ K j (Finsupp.single γ 1) ρ := by
  rw [Fmat_eq_natMat_infF, natMat_apply_posEquiv]

theorem Emat_lab (j : Fin τ.rank) (ρ γ : Label τ) :
    Emat τ K j (posEquiv τ ρ) (posEquiv τ γ) = infE τ K j (Finsupp.single γ 1) ρ := by
  rw [Emat_apply]; simp

theorem Fnz_root (hU : UnitStr τ K) (j : Fin τ.rank) {β β' : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (hβ' : IsRoot τ β') (e : β' + Pi.single j 1 = β) (h1 : β ≠ Pi.single j 1)
    (h2 : β ≠ -Pi.single j 1) :
    Fmat τ K j (posEquiv τ (Sum.inr ⟨β', hβ'⟩)) (posEquiv τ (Sum.inr ⟨β, hβ⟩)) ≠ 0 := by
  have e' : β - Pi.single j 1 = β' := by rw [← e]; abel
  rw [Fmat_lab, ← rootVec_eq_single_of_isRoot hβ, infF_rootVec_of_ne j hβ h1 h2, e',
    rootVec_eq_single_of_isRoot hβ']
  simp only [Finsupp.smul_apply, Finsupp.single_apply, if_true, smul_eq_mul, mul_one]
  exact hU.1 j β hβ h1 h2 (by rw [e']; exact hβ')

theorem Fnz_h (hU : UnitStr τ K) (j i : Fin τ.rank) (hij : i ≠ j) (hc : τ.cartan i j ≠ 0)
    {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (e : β = -Pi.single j 1) :
    Fmat τ K j (posEquiv τ (Sum.inr ⟨β, hβ⟩))
      (posEquiv τ (Sum.inl i)) ≠ 0 := by
  subst e
  rw [Fmat_lab]
  have := infF_hVec (τ := τ) (R := K) j i
  change infF τ K j (hVec τ K i) _ ≠ 0
  rw [this, rootVec_eq_single_of_isRoot (isRoot_neg_single τ j)]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, if_true, smul_eq_mul, mul_one]
  exact hU.2.2 i j hij hc

theorem Fnz_top (j : Fin τ.rank) {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (e : β = Pi.single j 1) :
    Fmat τ K j (posEquiv τ (Sum.inl j)) (posEquiv τ (Sum.inr ⟨β, hβ⟩)) ≠ 0 := by
  subst e
  rw [Fmat_lab]
  have := infF_rootVec_single (τ := τ) (R := K) j
  rw [rootVec_eq_single_of_isRoot (isRoot_single τ j)] at this
  rw [this]
  simp [hVec]

theorem Enz_root (hU : UnitStr τ K) (j : Fin τ.rank) {β β' : Fin τ.rank → ℤ} (hβ : IsRoot τ β)
    (hβ' : IsRoot τ β') (e : β + Pi.single j 1 = β') (h1 : β ≠ Pi.single j 1)
    (h2 : β ≠ -Pi.single j 1) :
    Emat τ K j (posEquiv τ (Sum.inr ⟨β', hβ'⟩)) (posEquiv τ (Sum.inr ⟨β, hβ⟩)) ≠ 0 := by
  rw [Emat_lab, ← rootVec_eq_single_of_isRoot hβ, infE_rootVec_of_ne j hβ h1 h2, e,
    rootVec_eq_single_of_isRoot hβ']
  simp only [Finsupp.smul_apply, Finsupp.single_apply, if_true, smul_eq_mul, mul_one]
  exact hU.2.1 j β hβ h1 h2 (by rw [e]; exact hβ')

theorem Enz_h (hU : UnitStr τ K) (j i : Fin τ.rank) (hij : i ≠ j) (hc : τ.cartan i j ≠ 0)
    {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (e : β = Pi.single j 1) :
    Emat τ K j (posEquiv τ (Sum.inr ⟨β, hβ⟩))
      (posEquiv τ (Sum.inl i)) ≠ 0 := by
  subst e
  rw [Emat_lab]
  have := infE_hVec (τ := τ) (R := K) j i
  change infE τ K j (hVec τ K i) _ ≠ 0
  rw [this, rootVec_eq_single_of_isRoot (isRoot_single τ j)]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, if_true, smul_eq_mul, mul_one]
  exact hU.2.2 i j hij hc

theorem Enz_bot (j : Fin τ.rank) {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (e : β = -Pi.single j 1) :
    Emat τ K j (posEquiv τ (Sum.inl j)) (posEquiv τ (Sum.inr ⟨β, hβ⟩)) ≠ 0 := by
  subst e
  rw [Emat_lab]
  have := infE_rootVec_neg_single (τ := τ) (R := K) j
  rw [rootVec_eq_single_of_isRoot (isRoot_neg_single τ j)] at this
  rw [this]
  simp [hVec]

/-! ### Single-term commutators -/

theorem commF_left {δ : Fin τ.rank → ℤ} (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (F : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hFs : ∀ x y : Label τ, F (posEquiv τ x) (posEquiv τ y) ≠ 0 → y.latticeWeight = x.latticeWeight + δ)
    (ρ ξ γ : Label τ) (hF : F (posEquiv τ ξ) (posEquiv τ γ) ≠ 0) (hξ : ξ.latticeWeight ≠ 0)
    (hnone : ∀ y : Label τ, y.latticeWeight ≠ ρ.latticeWeight + δ)
    (hA : A (posEquiv τ ρ) (posEquiv τ ξ) ≠ 0) :
    (A * F - F * A) (posEquiv τ ρ) (posEquiv τ γ) ≠ 0 := by
  rw [comm_single_left A F _ _ (posEquiv τ ξ)]
  · exact mul_ne_zero hA hF
  · intro x hx
    obtain ⟨x', rfl⟩ := (posEquiv τ).surjective x
    have h1 := hFs _ _ hx
    have h2 := hFs _ _ hF
    have : x'.latticeWeight = ξ.latticeWeight := by
      have := h1.symm.trans h2; exact add_right_cancel this
    rw [label_eq_of_lw this (by rw [this]; exact hξ)]
  · intro x hx
    obtain ⟨x', rfl⟩ := (posEquiv τ).surjective x
    exact absurd (hFs _ _ hx) (hnone x')

theorem commF_right {δ : Fin τ.rank → ℤ} (A : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) (F : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K)
    (hFs : ∀ x y : Label τ, F (posEquiv τ x) (posEquiv τ y) ≠ 0 → y.latticeWeight = x.latticeWeight + δ)
    (ρ ξ γ : Label τ) (hF : F (posEquiv τ ρ) (posEquiv τ ξ) ≠ 0) (hξ : ξ.latticeWeight ≠ 0)
    (hnone : ∀ y : Label τ, y.latticeWeight + δ ≠ γ.latticeWeight)
    (hA : A (posEquiv τ ξ) (posEquiv τ γ) ≠ 0) :
    (A * F - F * A) (posEquiv τ ρ) (posEquiv τ γ) ≠ 0 := by
  rw [comm_single_right A F _ _ (posEquiv τ ξ)]
  · exact neg_ne_zero.2 (mul_ne_zero hF hA)
  · intro x hx
    obtain ⟨x', rfl⟩ := (posEquiv τ).surjective x
    exact absurd (hFs _ _ hx).symm (hnone x')
  · intro x hx
    obtain ⟨x', rfl⟩ := (posEquiv τ).surjective x
    have h1 := hFs _ _ hx
    have h2 := hFs _ _ hF
    have : x'.latticeWeight = ξ.latticeWeight := h1.trans h2.symm
    rw [label_eq_of_lw this (by rw [this]; exact hξ)]

end CFSG.LeanEval.Ore.Chev
