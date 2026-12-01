module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDefs

/-!
# Bookkeeping for `matrixProjectiveConjugationHom` (node `lf-autform`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData

variable {K : Type} [Field K] {d : ℕ} (Q : QuadraticForm K (Fin d → K))

theorem af_inl_mem_sim {A : GL (Fin d) K} (hA : A ∈ matrixIsometries Q) :
    (SemidirectProduct.inl A : coordinateSemilinearGroup d K) ∈ similarityPairs Q := by
  refine ⟨1, fun v => ?_⟩
  have h := (mem_matrixIsometries_iff Q A).1 hA v
  rw [matrixLinearEquiv_apply] at h
  rw [coordinateSemilinearMap_apply]
  simpa using h


theorem af_conj_inl (x : matrixDerived Q)
    (hx : (SemidirectProduct.inl (x : GL (Fin d) K) : coordinateSemilinearGroup d K) ∈
      similarityPairs Q) :
    matrixProjectiveConjugationHom Q ⟨_, hx⟩ =
      MulAut.conj (matrixProjectiveProjection Q x) := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨A, rfl⟩ := matrixProjectiveProjection_surjective Q y
  change matrixProjectiveConjugation Q ⟨_, hx⟩ (matrixProjectiveProjection Q A) = _
  rw [matrixProjectiveConjugation_mk, MulAut.conj_apply]
  change matrixProjectiveProjection Q _ = matrixProjectiveProjection Q x *
    matrixProjectiveProjection Q A * (matrixProjectiveProjection Q x)⁻¹
  rw [← map_mul, ← map_inv, ← map_mul]
  congr 1

theorem af_conj_scalar (c : Kˣ)
    (hc : (SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin d) c) :
      coordinateSemilinearGroup d K) ∈ similarityPairs Q) :
    matrixProjectiveConjugationHom Q ⟨_, hc⟩ = 1 := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨A, rfl⟩ := matrixProjectiveProjection_surjective Q y
  change matrixProjectiveConjugation Q ⟨_, hc⟩ (matrixProjectiveProjection Q A) = _
  rw [matrixProjectiveConjugation_mk, MulAut.one_apply]
  congr 1
  apply Subtype.ext
  rw [matrixDerivedConjugation_val]
  have hcent : GeneralLinearGroup.scalar (Fin d) c ∈ Subgroup.center (GL (Fin d) K) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨c, rfl⟩
  simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply]
  rw [← Subgroup.mem_center_iff.mp hcent A, mul_assoc, mul_inv_cancel, mul_one]


theorem af_inl_scalar_mem_sim (c : Kˣ) :
    (SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin d) c) :
      coordinateSemilinearGroup d K) ∈ similarityPairs Q := by
  refine ⟨c ^ 2, fun v => ?_⟩
  rw [coordinateSemilinearMap_apply]
  have : (GeneralLinearGroup.scalar (Fin d) c : GL (Fin d) K).val *ᵥ
      (fun i => (SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin d) c) :
        coordinateSemilinearGroup d K).right (v i)) = (c : K) • v := by
    ext i
    simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mulVec_smul]
  simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl] at this ⊢
  rw [this, QuadraticMap.map_smul]
  simp [sq]

theorem af_assemble (g : similarityPairs Q) (x : matrixDerived Q) (c : Kˣ) (r : GL (Fin d) K)
    (σ : K ≃+* K)
    (hg : g.val = SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin d) c * x.val * r) *
      SemidirectProduct.inr σ)
    (hs : (SemidirectProduct.inl r * SemidirectProduct.inr σ : coordinateSemilinearGroup d K) ∈
      similarityPairs Q) :
    matrixProjectiveConjugationHom Q g =
      MulAut.conj (matrixProjectiveProjection Q x) * matrixProjectiveConjugationHom Q ⟨_, hs⟩ := by
  have hxm : (SemidirectProduct.inl (x : GL (Fin d) K) : coordinateSemilinearGroup d K) ∈
      similarityPairs Q := af_inl_mem_sim Q (matrixDerived_le_isometries Q x.2)
  have hcm := af_inl_scalar_mem_sim Q c
  have hgeq : g = ⟨_, hcm⟩ * ⟨_, hxm⟩ * ⟨_, hs⟩ := by
    apply Subtype.ext
    rw [hg]
    change _ = SemidirectProduct.inl (GeneralLinearGroup.scalar (Fin d) c) *
      SemidirectProduct.inl (x : GL (Fin d) K) *
      (SemidirectProduct.inl r * SemidirectProduct.inr σ)
    rw [← map_mul, mul_assoc, ← mul_assoc (SemidirectProduct.inl _), ← map_mul, mul_assoc]
  rw [hgeq, map_mul, map_mul, af_conj_scalar Q c hcm, af_conj_inl Q x hxm, one_mul]


/-- `matrixDerived Q` is the preimage of `⁅O, O⁆` under `matrixLinearIso`. -/
theorem af_mem_matrixDerived_iff (x : GL (Fin d) K) :
    x ∈ matrixDerived Q ↔
      matrixLinearIso x ∈ ⁅TauCeti.QuadraticMap.orthogonalGroup Q,
        TauCeti.QuadraticMap.orthogonalGroup Q⁆ := by
  have h1 : matrixIsometries Q =
      (TauCeti.QuadraticMap.orthogonalGroup Q).map (matrixLinearIso (d := d) (K := K)).symm.toMonoidHom := by
    ext y
    simp only [matrixIsometries, Subgroup.mem_comap, Subgroup.mem_map]
    constructor
    · intro hy
      exact ⟨matrixLinearIso y, hy, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  have h2 : matrixDerived Q = (⁅TauCeti.QuadraticMap.orthogonalGroup Q,
      TauCeti.QuadraticMap.orthogonalGroup Q⁆).map
        (matrixLinearIso (d := d) (K := K)).symm.toMonoidHom := by
    rw [matrixDerived, h1, Subgroup.map_commutator]
  rw [h2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨matrixLinearIso x, hx, by simp⟩

/-- Linear part of a semilinear similarity (field automorphisms act on `Q` by `σ`). -/
theorem af_linear_part (hσQ : ∀ (σ : K ≃+* K) (v : Fin d → K), Q (fun i => σ (v i)) = σ (Q v))
    (g : similarityPairs Q) :
    ∃ μ : Kˣ, ∀ w : Fin d → K, Q (g.val.left.val *ᵥ w) = μ * Q w := by
  obtain ⟨μ, hμ⟩ := g.2
  refine ⟨μ, fun w => ?_⟩
  have h := hμ (fun i => g.val.right.symm (w i))
  rw [coordinateSemilinearMap_apply] at h
  have e : (fun i => g.val.right (g.val.right.symm (w i))) = w := by
    funext i; simp
  rw [e] at h
  rw [h, hσQ g.val.right.symm w]
  simp

/-- `inl r * inr σ` is a similarity pair when `r` is an isometry and `σ` fixes `Q`. -/
theorem af_std_mem_sim (hσQ : ∀ (σ : K ≃+* K) (v : Fin d → K), Q (fun i => σ (v i)) = σ (Q v))
    {r : GL (Fin d) K} (hr : r ∈ matrixIsometries Q) (σ : K ≃+* K) :
    (SemidirectProduct.inl r * SemidirectProduct.inr σ : coordinateSemilinearGroup d K) ∈
      similarityPairs Q := by
  refine ⟨1, fun v => ?_⟩
  rw [coordinateSemilinearMap_apply]
  have h := (mem_matrixIsometries_iff Q r).1 hr (fun i => σ (v i))
  rw [matrixLinearEquiv_apply] at h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one,
    MulAut.one_apply, mul_one, one_mul, Units.val_one]
  rw [h, hσQ]

theorem af_scalar_mulVec (c : Kˣ) (v : Fin d → K) :
    (GeneralLinearGroup.scalar (Fin d) c : GL (Fin d) K).val *ᵥ v = (c : K) • v := by
  ext i
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mulVec_smul]


theorem af_inl_mem_sim_of_mult {R : GL (Fin d) K} (μ : Kˣ)
    (hR : ∀ w, Q (R.val *ᵥ w) = μ * Q w) :
    (SemidirectProduct.inl R : coordinateSemilinearGroup d K) ∈ similarityPairs Q := by
  refine ⟨μ, fun v => ?_⟩
  rw [coordinateSemilinearMap_apply]
  simpa using hR v

/-- `inl R * inr σ` is a similarity pair when `R` is a similitude and `σ` fixes `Q`. -/
theorem af_std_mem_sim' (hσQ : ∀ (σ : K ≃+* K) (v : Fin d → K), Q (fun i => σ (v i)) = σ (Q v))
    {R : GL (Fin d) K} (μ : Kˣ) (hR : ∀ w, Q (R.val *ᵥ w) = μ * Q w) (σ : K ≃+* K) :
    (SemidirectProduct.inl R * SemidirectProduct.inr σ : coordinateSemilinearGroup d K) ∈
      similarityPairs Q := by
  refine ⟨μ, fun v => ?_⟩
  rw [coordinateSemilinearMap_apply]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one,
    MulAut.one_apply, mul_one, one_mul]
  rw [hR, hσQ]

/-- `matrixDerived` is normalised by (the linear part of) a similitude. -/
theorem af_derived_conj {D : GL (Fin d) K} (μ : Kˣ) (hD : ∀ w, Q (D.val *ᵥ w) = μ * Q w)
    {x : GL (Fin d) K} (hx : x ∈ matrixDerived Q) : D * x * D⁻¹ ∈ matrixDerived Q := by
  have hDm := af_inl_mem_sim_of_mult Q μ hD
  have := matrixDerived_invariant Q ⟨_, hDm⟩
  have hmem : matrixConjugation (SemidirectProduct.inl D) x ∈ matrixDerived Q := by
    rw [← this]
    exact Subgroup.mem_map_of_mem _ hx
  have e : matrixConjugation (SemidirectProduct.inl D : coordinateSemilinearGroup d K) x =
      D * x * D⁻¹ := by
    rw [matrixConjugation_apply]
    simp
  rwa [e] at hmem

end NikolovSegal.Quasisimple.LargeField.AutForm
