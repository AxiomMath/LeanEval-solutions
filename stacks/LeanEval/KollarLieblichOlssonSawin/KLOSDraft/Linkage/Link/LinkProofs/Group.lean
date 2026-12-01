module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra

set_option maxSynthPendingDepth 3

/-!
# Group theory for the end of P-8.7.7 (Step 5)

`k[Z∩W]ˣ / (k[Z]ˣ · Γ_Z)` torsion with `Γ_Z` finitely generated gives `k[Z∩W]ˣ / k[Z]ˣ` of finite
`ℚ`-rank.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.LP

/-- An abelian group `Q` having a finitely generated subgroup `Γ` such that every element has a
positive power in `Γ` has finite `ℚ`-rank. -/
theorem qRankFinite_of_torsion_quot {Q : Type*} [CommGroup Q] (Γ : Subgroup Q) (hΓ : Γ.FG)
    (h : ∀ q : Q, ∃ N : ℕ, 0 < N ∧ q ^ N ∈ Γ) : QRankFinite Q := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.1 hΓ
  unfold QRankFinite
  refine Module.finite_def.2 ⟨S.image (fun g : Q => (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul g), ?_⟩
  set V := Submodule.span ℚ ((S.image (fun g : Q => (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul g) : Finset _) :
    Set (ℚ ⊗[ℤ] Additive Q)) with hV
  have hΓmem : ∀ y ∈ Γ, (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul y ∈ V := by
    intro y hy
    rw [← hS] at hy
    induction hy using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span (by simp; exact ⟨x, by simpa using hx, rfl⟩)
    | one => simp
    | mul x y _ _ hx hy =>
      rw [ofMul_mul, TensorProduct.tmul_add]; exact V.add_mem hx hy
    | inv x _ hx =>
      rw [ofMul_inv, TensorProduct.tmul_neg]; exact V.neg_mem hx
  have h1 : ∀ q : Q, (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul q ∈ V := by
    intro q
    obtain ⟨N, hN, hq⟩ := h q
    have h2 := hΓmem _ hq
    rw [ofMul_pow] at h2
    have h3 : (1 : ℚ) ⊗ₜ[ℤ] (N • Additive.ofMul q) = (N : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul q) := by
      rw [Nat.cast_smul_eq_nsmul ℚ]
      exact map_nsmul (TensorProduct.mk ℤ ℚ (Additive Q) 1) N (Additive.ofMul q)
    rw [h3] at h2
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have := V.smul_mem ((N : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ hN', one_smul] at this
  rw [eq_top_iff]
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact V.zero_mem
  | tmul a b =>
    have : a ⊗ₜ[ℤ] b = a • ((1 : ℚ) ⊗ₜ[ℤ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact V.smul_mem a (h1 (Additive.toMul b))
  | add x y hx hy => exact V.add_mem (hx trivial) (hy trivial)

theorem cokerQRankFinite_of_torsion_mod {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (Γ : Subgroup Bˣ) (hΓ : Γ.FG)
    (h : ∀ σ : Bˣ, ∃ N : ℕ, 0 < N ∧ σ ^ N ∈ (Units.map (φ : A →* B)).range ⊔ Γ) :
    CokerQRankFinite φ := by
  classical
  unfold CokerQRankFinite
  refine qRankFinite_of_torsion_quot (Γ.map (QuotientGroup.mk' (Units.map (φ : A →* B)).range))
    (by
      obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.1 hΓ
      refine Subgroup.isMulFG_iff.2 ⟨S.image (QuotientGroup.mk' (Units.map (φ : A →* B)).range), ?_⟩
      rw [Finset.coe_image, ← MonoidHom.map_closure, hS]) ?_
  intro q
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective (Units.map (φ : A →* B)).range q
  obtain ⟨N, hN, hσ⟩ := h σ
  refine ⟨N, hN, ?_⟩
  rw [← map_pow]
  obtain ⟨i, hi, g, hg, hig⟩ := Subgroup.mem_sup.1 hσ
  refine ⟨g, hg, ?_⟩
  simp only [QuotientGroup.mk'_apply]
  rw [← hig]
  rw [QuotientGroup.eq]
  simpa using hi

end KLOS.Link.LP

end
