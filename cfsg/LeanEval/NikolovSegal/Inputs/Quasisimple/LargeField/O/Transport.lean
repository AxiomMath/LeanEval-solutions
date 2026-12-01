module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.Desc
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.Bridge

/-!
# Transport of the standard classes to the uniform model (node `om_lf_transport`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance
open NikolovSegal.Quasisimple.LargeField.AutForm

variable {K : Type} [Field K] [Finite K]

section Generic

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {d : ℕ}

/-- The composite carrier isomorphism. -/
@[expose] noncomputable def oEGen (e1 : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e1 i))) {Hs : Subgroup (GL ι₂ K)} (hΩ : StatedOmega Q₂ = Hs)
    (Qs : QuadraticForm K (ι₁ → K)) (hQs : ⇑Qs = Q₁) (eI : ι₁ ≃ Fin d) :
    StatedProj Hs ≃* matrixProjectiveDerived (reindexQuadraticForm eI Qs) :=
  ((obr_reindexProj e1 h).trans (obr_projCongrEq hΩ)).symm.trans
    (statedProjectiveReindexEquiv eI Qs hQs)

theorem oEGen_mk (e1 : ι₁ ≃ ι₂) {Q₁ : (ι₁ → K) → K} {Q₂ : (ι₂ → K) → K}
    (h : ∀ v, Q₂ v = Q₁ (fun i => v (e1 i))) {Hs : Subgroup (GL ι₂ K)} (hΩ : StatedOmega Q₂ = Hs)
    (Qs : QuadraticForm K (ι₁ → K)) (hQs : ⇑Qs = Q₁) (eI : ι₁ ≃ Fin d) (y : Hs) :
    ∃ z : matrixDerived (reindexQuadraticForm eI Qs),
      oEGen e1 h hΩ Qs hQs eI (y : StatedProj Hs) = matrixProjectiveProjection _ z ∧
      (z.val : Matrix (Fin d) (Fin d) K) =
        Matrix.reindex (e1.symm.trans eI) (e1.symm.trans eI) (y.val : Matrix ι₂ ι₂ K) := by
  subst hΩ
  have hy : (y : GL ι₂ K) ∈ (StatedOmega Q₁).map (obr_gl e1).toMonoidHom := by
    rw [obr_gl_map e1 h]; exact y.2
  obtain ⟨A, hA, hAy⟩ := hy
  refine ⟨statedDerivedReindexEquiv eI Qs hQs ⟨A, hA⟩, ?_, ?_⟩
  · have hsymm : ((obr_reindexProj e1 h).trans (obr_projCongrEq (rfl : StatedOmega Q₂ =
      StatedOmega Q₂))).symm
        ((y : StatedOmega Q₂) : StatedProj (StatedOmega Q₂)) =
        ((⟨A, hA⟩ : StatedOmega Q₁) : StatedProj (StatedOmega Q₁)) := by
      rw [MulEquiv.symm_apply_eq]
      show _ = ((⟨obr_gl e1 A, _⟩ : StatedOmega Q₂) : StatedProj (StatedOmega Q₂))
      congr 1
      exact Subtype.ext hAy.symm
    unfold oEGen
    rw [MulEquiv.trans_apply, hsymm]
    exact statedProjectiveReindexEquiv_mk eI Qs hQs ⟨A, hA⟩
  · rw [statedDerivedReindexEquiv_val, reindexMatrixEquiv_val]
    have : (y.val : Matrix ι₂ ι₂ K) = Matrix.reindex e1 e1 A.val := by
      rw [← hAy]; rfl
    rw [this]
    ext i j
    simp [Matrix.reindex_apply]

end Generic

section Sim

variable {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

theorem o_isom_reindex (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d) (Qc : QuadraticForm K (Fin d → K))
    (hfQ : ∀ v : Fin d → K, Qc v = Qf M₀ (fun i => v (f i))) (X : Matrix (OI m κ) (OI m κ) K) :
    (∀ v, Qf M₀ (X *ᵥ v) = Qf M₀ v) ↔ (∀ u, Qc ((Matrix.reindex f f X) *ᵥ u) = Qc u) := by
  have key : ∀ u : Fin d → K, (fun i => ((Matrix.reindex f f X) *ᵥ u) (f i)) =
      X *ᵥ (fun i => u (f i)) := by
    intro u; funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp f]
    simp
  constructor
  · intro h u
    rw [hfQ, hfQ, key]; exact h _
  · intro h v
    have := h (fun j => v (f.symm j))
    rw [hfQ, hfQ, key] at this
    simpa using this

theorem o_isom_reindex_vec (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d) (X : Matrix (OI m κ) (OI m κ) K)
    (u : Fin d → K) : (fun i => ((Matrix.reindex f f X) *ᵥ u) (f i)) = X *ᵥ (fun i => u (f i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp f]
  simp

/-- The matrix of a coordinate similarity, in the uniform index type. -/
@[expose] noncomputable def oSimMat (f : OI m κ ≃ Fin d) (g : coordinateSemilinearGroup d K) :
    GL (OI m κ) K := (reindexMatrixEquiv f).symm g.left

theorem oSimMat_reindex (f : OI m κ ≃ Fin d) (g : coordinateSemilinearGroup d K) :
    reindexMatrixEquiv f (oSimMat f g) = g.left := (reindexMatrixEquiv f).apply_symm_apply _

theorem oSim_OHs (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d) (Qc : QuadraticForm K (Fin d → K))
    (hfQ : ∀ v : Fin d → K, Qc v = Qf M₀ (fun i => v (f i))) (s : similarityPairs Qc) :
    OHs M₀ (oSimMat f s.val) s.val.right := by
  intro x hx
  obtain ⟨μ, hμ⟩ := s.property
  set g := s.val with hg
  set σ := g.right with hσ
  have hL : (reindexMatrixEquiv f (oSimMat f g)) = g.left := oSimMat_reindex f g
  have hY : Matrix.reindex f f ((omAut (oSimMat f g) σ x : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ)
      K) =
      (g.left : Matrix (Fin d) (Fin d) K) *
          (Matrix.reindex f f (x : Matrix (OI m κ) (OI m κ) K)).map σ *
        ((g.left⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := by
    have h1 := reindexMatrixEquiv_val f (omAut (oSimMat f g) σ x)
    rw [← h1, omAut_apply]
    show (reindexMatrixEquiv f (oSimMat f g * omMap σ x * (oSimMat f g)⁻¹) : GL (Fin d) K).val = _
    rw [map_mul, map_mul, map_inv, hL]
    simp only [Units.val_mul]
    congr 2
  rw [mem_OG, o_isom_reindex M₀ f Qc hfQ]
  intro u
  have hx' := (o_isom_reindex M₀ f Qc hfQ _).1 (mem_OG.1 hx)
  rw [hY]
  set L : Matrix (Fin d) (Fin d) K := (g.left : Matrix (Fin d) (Fin d) K) with hLdef
  set X' := Matrix.reindex f f (x : Matrix (OI m κ) (OI m κ) K) with hX'
  set u₁ : Fin d → K := ((g.left⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) *ᵥ u with hu₁
  have hu : L *ᵥ u₁ = u := by
    rw [hu₁, Matrix.mulVec_mulVec]
    have : L * ((g.left⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) = 1 := by
      rw [hLdef]; exact Units.mul_inv _
    rw [this, Matrix.one_mulVec]
  have hw : u₁ = fun i => σ (σ.symm (u₁ i)) := by funext i; simp
  set w : Fin d → K := fun i => σ.symm (u₁ i) with hwdef
  have e1 : (L * X'.map σ * ((g.left⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)) *ᵥ u =
      L *ᵥ (X'.map σ *ᵥ u₁) := by
    rw [hu₁]; simp only [Matrix.mulVec_mulVec, mul_assoc]
  have e2 : X'.map σ *ᵥ u₁ = fun i => σ ((X' *ᵥ w) i) := by
    funext i
    have := RingHom.map_mulVec σ.toRingHom X' w i
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
    have hσw : (⇑σ ∘ w) = u₁ := by funext i; simp [hwdef]
    rw [this, hσw]
  have e3 : Qc (L *ᵥ (fun i => σ ((X' *ᵥ w) i))) = Qc (L *ᵥ u₁) := by
    have h1 := hμ (X' *ᵥ w)
    have h2 := hμ w
    have h3 : (coordinateSemilinearMap g) (X' *ᵥ w) = L *ᵥ (fun i => σ ((X' *ᵥ w) i)) := rfl
    have h4 : (coordinateSemilinearMap g) w = L *ᵥ u₁ := by
      show L *ᵥ (fun i => σ (w i)) = _
      congr 1; funext i; simp [hwdef]
    rw [h3] at h1; rw [h4] at h2
    rw [h1, h2, hx' w]
  rw [e1, e2, e3, hu]

theorem oSim_reindex_aut (f : OI m κ ≃ Fin d) (g : coordinateSemilinearGroup d K)
    (y : GL (OI m κ) K) :
    reindexMatrixEquiv f (omAut (oSimMat f g) g.right y) =
      g.left * CFSG.ComponentClassification.CatalogueBHigherLinearField.glFieldAut (Fin d) K g.right
          (reindexMatrixEquiv f y) *
        g.left⁻¹ := by
  rw [omAut_apply]
  show reindexMatrixEquiv f (oSimMat f g * omMap g.right y * (oSimMat f g)⁻¹) = _
  rw [map_mul, map_mul, map_inv, oSimMat_reindex]
  congr 2
theorem oSim_desc (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d) (Qc : QuadraticForm K (Fin d → K))
    (hfQ : ∀ v : Fin d → K, Qc v = Qf M₀ (fun i => v (f i)))
    (E : OmG m M₀ ⧸ OSc m κ K M₀ ≃* matrixProjectiveDerived Qc)
    (hE : ∀ y : OmG m M₀, ∃ z : matrixDerived Qc,
      E (y : OmG m M₀ ⧸ OSc m κ K M₀) = matrixProjectiveProjection Qc z ∧
      (z.val : Matrix (Fin d) (Fin d) K) = Matrix.reindex f f (y.val : Matrix (OI m κ) (OI m κ) K))
    (s : similarityPairs Qc) :
    obr_tr E (omDesc M₀ (oSim_OHs M₀ f Qc hfQ s)) = matrixProjectiveConjugationHom Qc s := by
  ext t
  obtain ⟨t, rfl⟩ := E.surjective t
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨z, hz, hzv⟩ := hE y
  obtain ⟨z₂, hz₂, hz₂v⟩ := hE (omRes M₀ (oSim_OHs M₀ f Qc hfQ s) y)
  show E (omDesc M₀ _ (E.symm (E _))) = _
  rw [MulEquiv.symm_apply_apply, omDesc_mk, hz₂]
  show _ = matrixProjectiveConjugation Qc s (E _)
  rw [hz, matrixProjectiveConjugation_mk]
  congr 1
  apply Subtype.ext
  apply Units.ext
  rw [matrixDerivedConjugation_val, hz₂v]
  have hzGL : (z.val : GL (Fin d) K) = reindexMatrixEquiv f (y.val : GL (OI m κ) K) :=
    Units.ext (by rw [reindexMatrixEquiv_val]; exact hzv)
  rw [hzGL, ← oSim_reindex_aut, reindexMatrixEquiv_val]
  rfl

theorem oSim_form (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d) (Qc : QuadraticForm K (Fin d → K))
    (hfQ : ∀ v : Fin d → K, Qc v = Qf M₀ (fun i => v (f i))) (g : coordinateSemilinearGroup d K)
    (μ : Kˣ) (hμ : ∀ v, Qc (coordinateSemilinearMap g v) = (μ : K) * g.right (Qc v))
    (w : OI m κ → K) :
    Qf M₀ (((oSimMat f g : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ (fun i => g.right (w i)))
        =
      (μ : K) * g.right (Qf M₀ w) := by
  have hL : Matrix.reindex f f ((oSimMat f g : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) =
      (g.left : Matrix (Fin d) (Fin d) K) := by
    rw [← reindexMatrixEquiv_val, oSimMat_reindex]
  have key := (o_isom_reindex_vec M₀ f ((oSimMat f g : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K))
  have h1 := hμ (fun j => w (f.symm j))
  rw [hfQ, hfQ] at h1
  have e1 : (fun i => (coordinateSemilinearMap g (fun j => w (f.symm j))) (f i)) =
      ((oSimMat f g : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ (fun i => g.right (w i)) := by
    rw [coordinateSemilinearMap_apply, ← hL]
    rw [key]
    congr 1
    funext i; simp
  rw [e1] at h1
  simpa using h1

end Sim

end NikolovSegal.Quasisimple.LargeField.O
