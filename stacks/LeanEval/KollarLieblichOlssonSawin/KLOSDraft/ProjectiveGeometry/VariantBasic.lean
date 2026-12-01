module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable

set_option maxSynthPendingDepth 3

/-!
# Linear algebra of points and subspaces for the variant fundamental theorem (KLOS §2.2)

Elementary facts on points `p : ℙ K V`, the subspace `ln p q` they span, the sets `projPoints W`,
and dimension counting, used in the proof of `KLOS.variant_ftpg`.
-/

@[expose] public noncomputable section

namespace KLOS.Variant

open Module Projectivization
open scoped LinearAlgebra.Projectivization

section Basic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mem_projPoints_iff {W : Submodule K V} {p : ℙ K V} : p ∈ projPoints W ↔ p.submodule ≤ W :=
  Iff.rfl

theorem submodule_le_iff {W : Submodule K V} {p : ℙ K V} : p.submodule ≤ W ↔ p.rep ∈ W := by
  rw [submodule_eq, Submodule.span_singleton_le_iff_mem]

theorem projPoints_subset_iff {W W' : Submodule K V} :
    projPoints W ⊆ projPoints W' ↔ W ≤ W' := by
  constructor
  · intro h v hv
    by_cases h0 : v = 0
    · simp [h0]
    · have : mk K v h0 ∈ projPoints W := by
        rw [mem_projPoints_iff, submodule_mk]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 hv
      have := h this
      rw [mem_projPoints_iff, submodule_mk] at this
      exact (Submodule.span_singleton_le_iff_mem _ _).1 this
  · intro h p hp
    exact le_trans hp h

theorem projPoints_inj {W W' : Submodule K V} (h : projPoints W = projPoints W') : W = W' :=
  le_antisymm (projPoints_subset_iff.1 h.subset) (projPoints_subset_iff.1 h.symm.subset)

theorem projPoints_inf (A B : Submodule K V) :
    projPoints (A ⊓ B) = projPoints A ∩ projPoints B := by
  ext p; simp [mem_projPoints_iff]

theorem projPoints_sup_left {A B : Submodule K V} : projPoints A ⊆ projPoints (A ⊔ B) :=
  projPoints_subset_iff.2 le_sup_left

/-- The line (subspace) spanned by two points. -/
abbrev ln (p q : ℙ K V) : Submodule K V := p.submodule ⊔ q.submodule

theorem left_le_ln (p q : ℙ K V) : p.submodule ≤ ln p q := le_sup_left
theorem right_le_ln (p q : ℙ K V) : q.submodule ≤ ln p q := le_sup_right
theorem ln_comm (p q : ℙ K V) : ln p q = ln q p := sup_comm _ _

theorem ln_le_iff {p q : ℙ K V} {W : Submodule K V} :
    ln p q ≤ W ↔ p.submodule ≤ W ∧ q.submodule ≤ W := sup_le_iff

variable [FiniteDimensional K V]

theorem finrank_sup_point_le (W : Submodule K V) (p : ℙ K V) :
    finrank K (W ⊔ p.submodule : Submodule K V) ≤ finrank K W + 1 := by
  have := Submodule.finrank_add_le_finrank_add_finrank W p.submodule
  rwa [finrank_submodule] at this

theorem inf_point_eq_bot {W : Submodule K V} {p : ℙ K V} (h : ¬ p.submodule ≤ W) :
    W ⊓ p.submodule = ⊥ := by
  by_contra hne
  have h1 : 1 ≤ finrank K (W ⊓ p.submodule : Submodule K V) := Submodule.one_le_finrank_iff.2 hne
  have h2 := Submodule.finrank_mono (inf_le_right : W ⊓ p.submodule ≤ p.submodule)
  rw [finrank_submodule] at h2
  have : W ⊓ p.submodule = p.submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [finrank_submodule]; omega)
  exact h (calc p.submodule = W ⊓ p.submodule := this.symm
    _ ≤ W := inf_le_left)

theorem finrank_sup_point_of_not_le {W : Submodule K V} {p : ℙ K V} (h : ¬ p.submodule ≤ W) :
    finrank K (W ⊔ p.submodule : Submodule K V) = finrank K W + 1 := by
  have := Submodule.finrank_sup_add_finrank_inf_eq W p.submodule
  rw [inf_point_eq_bot h, finrank_bot, finrank_submodule] at this
  omega

theorem submodule_le_submodule_iff {p q : ℙ K V} : p.submodule ≤ q.submodule ↔ p = q := by
  constructor
  · intro h
    exact submodule_injective (Submodule.eq_of_le_of_finrank_eq h (by simp [finrank_submodule]))
  · rintro rfl; exact le_rfl

theorem finrank_ln {p q : ℙ K V} (h : p ≠ q) : finrank K (ln p q) = 2 := by
  have hne : ¬ q.submodule ≤ p.submodule := fun hle => h (submodule_le_submodule_iff.1 hle).symm
  have := finrank_sup_point_of_not_le hne
  rw [finrank_submodule] at this
  exact this

theorem sup_eq_of_le_sup {W : Submodule K V} {p q : ℙ K V} (hp : p.submodule ≤ W ⊔ q.submodule)
    (hpW : ¬ p.submodule ≤ W) : W ⊔ p.submodule = W ⊔ q.submodule := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le le_sup_left hp)
  rw [finrank_sup_point_of_not_le hpW]
  exact finrank_sup_point_le W q

/-- Exchange property. -/
theorem le_sup_of_le_sup {W : Submodule K V} {p q : ℙ K V} (hp : p.submodule ≤ W ⊔ q.submodule)
    (hpW : ¬ p.submodule ≤ W) : q.submodule ≤ W ⊔ p.submodule := by
  rw [sup_eq_of_le_sup hp hpW]; exact le_sup_right

theorem ln_eq_of_le_ln {p q r : ℙ K V} (hpq : p ≠ q) (hr : r.submodule ≤ ln p q) (hrp : r ≠ p) :
    ln p r = ln p q := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left hr)
  rw [finrank_ln hpq, finrank_ln hrp.symm]

theorem eq_ln_of_le {ℓ : Submodule K V} (hℓ : finrank K ℓ = 2) {p q : ℙ K V} (hpq : p ≠ q)
    (hp : p.submodule ≤ ℓ) (hq : q.submodule ≤ ℓ) : ln p q = ℓ :=
  Submodule.eq_of_le_of_finrank_eq (sup_le hp hq) (by rw [finrank_ln hpq, hℓ])

theorem two_le_finrank_of_ne {M : Submodule K V} {p q : ℙ K V} (hpq : p ≠ q)
    (hp : p.submodule ≤ M) (hq : q.submodule ≤ M) : 2 ≤ finrank K M := by
  have := Submodule.finrank_mono (sup_le hp hq : ln p q ≤ M)
  rw [finrank_ln hpq] at this
  exact this

theorem finrank_inf_ge {A B C : Submodule K V} (h : A ⊔ B ≤ C) :
    finrank K A + finrank K B ≤ finrank K C + finrank K (A ⊓ B : Submodule K V) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  have := Submodule.finrank_mono h
  omega

theorem exists_point_eq {M : Submodule K V} (h : finrank K M = 1) : ∃ ρ : ℙ K V, ρ.submodule = M :=
  ⟨mk'' M h, submodule_mk'' M h⟩

theorem finrank_inf_le_one {ℓ W : Submodule K V} (hℓ : finrank K ℓ = 2) (h : ¬ ℓ ≤ W) :
    finrank K (ℓ ⊓ W : Submodule K V) ≤ 1 := by
  by_contra hc
  have : ℓ ⊓ W = ℓ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
    have := Submodule.finrank_mono (inf_le_left : ℓ ⊓ W ≤ ℓ); omega)
  exact h (this ▸ inf_le_right)

theorem infinite_projPoints [Infinite K] {M : Submodule K V} (h : 2 ≤ finrank K M) :
    (projPoints M).Infinite := by
  have h1 : 1 ≤ finrank K M := by omega
  obtain ⟨u, huM, hu0⟩ : ∃ u ∈ M, u ≠ 0 := by
    by_contra hc
    push Not at hc
    have : M = ⊥ := by ext x; simp only [Submodule.mem_bot]; exact ⟨hc x, by rintro rfl; exact zero_mem _⟩
    rw [this] at h1; simp at h1
  have hlt : K ∙ u < M := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 huM) ?_
    intro heq
    rw [← heq, finrank_span_singleton hu0] at h; omega
  obtain ⟨w, hwM, hwu⟩ := SetLike.exists_of_lt hlt
  have hli : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right hu0, rfl⟩
    · exfalso
      apply hwu
      have : w = (-(b⁻¹ * a)) • u := by
        have : b • w = -(a • u) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hab
        calc w = b⁻¹ • (b • w) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = _ := by rw [this, smul_neg, smul_smul, ← neg_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have hne : ∀ a : K, u + a • w ≠ 0 := fun a h0 => by
    have := hli 1 a (by simpa using h0); exact one_ne_zero this.1
  have hmem : ∀ a : K, u + a • w ∈ M := fun a => M.add_mem huM (M.smul_mem a hwM)
  refine Set.infinite_of_injective_forall_mem (f := fun a : K => mk K (u + a • w) (hne a)) ?_ ?_
  · intro a b hab
    simp only [mk_eq_mk_iff'] at hab
    obtain ⟨c, hc⟩ := hab
    have := hli (c - 1) (c * b - a) (by
      calc (c - 1) • u + (c * b - a) • w = c • (u + b • w) - (u + a • w) := by module
        _ = 0 := by rw [hc]; simp)
    have h2 : c * b = a := by linear_combination this.2
    have h1 : c = 1 := by linear_combination this.1
    rw [h1] at h2; simpa using h2.symm
  · intro a
    rw [mem_projPoints_iff, submodule_mk]
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (hmem a)

end Basic

end KLOS.Variant

end
