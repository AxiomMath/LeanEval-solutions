module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs

/-!
# From an abstract semilinear action to a `LieC.LinearModel`

A faithful action `φ : S →* (V →ₗ[K] V)ˣ` on a space `V` with a coordinate system
`c : V ≃ₗ[K] (Fin N → K)`, together with a subgroup `Γ` of `MulAut S` of index `≤ 6` all of whose
elements act semilinearly on `V`, gives a `LieC.LinearModel S N K`.
-/

@[expose] public section

namespace NikolovSegal.MS

open LieC

/-- The matrix of an endomorphism of `V` in the coordinates `c`, as a monoid hom. -/
noncomputable def endToMatrix {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ}
    (c : V ≃ₗ[K] (Fin N → K)) : Module.End K V →* Matrix (Fin N) (Fin N) K where
  toFun f := LinearMap.toMatrix' (c.toLinearMap ∘ₗ f ∘ₗ c.symm.toLinearMap)
  map_one' := by
    have : c.toLinearMap ∘ₗ (1 : Module.End K V) ∘ₗ c.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  map_mul' f g := by
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    ext v; simp

theorem endToMatrix_mulVec {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ}
    (c : V ≃ₗ[K] (Fin N → K)) (f : Module.End K V) (v : V) :
    (endToMatrix c f).mulVec (c v) = c (f v) := by
  simp [endToMatrix, LinearMap.toMatrix'_mulVec]

theorem endToMatrix_injective {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {N : ℕ} (c : V ≃ₗ[K] (Fin N → K)) : Function.Injective (endToMatrix c) := by
  intro f g h
  have h' := LinearMap.toMatrix'.injective h
  ext v
  have := congrArg (fun F => c.symm (F (c v))) h'
  simpa using this

/-- Abstract criterion for a linear model. -/
theorem nonempty_linearModel_of_semilinear {S : Type*} [Group S] {K : Type} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ} (c : V ≃ₗ[K] (Fin N → K))
    (φ : S →* (Module.End K V)ˣ) (hφ : Function.Injective φ)
    (Γ : Subgroup (MulAut S)) (hΓ : Γ.index ≤ 6)
    (h : ∀ α ∈ Γ, ∃ σ : K ≃+* K, ∃ ψ : V ≃+ V, (∀ (a : K) v, ψ (a • v) = σ a • ψ v) ∧
      ∀ (s : S) (v : V), (φ (α s) : Module.End K V) (ψ v) = ψ ((φ s : Module.End K V) v)) :
    Nonempty (LinearModel S N K) := by
  refine ⟨⟨(Units.map (endToMatrix c)).comp φ, ?_, Γ, hΓ, fun α hα => ?_⟩⟩
  · intro s t hst
    apply hφ
    apply Units.ext
    apply endToMatrix_injective c
    simpa using congrArg (fun u : (Matrix (Fin N) (Fin N) K)ˣ => (u : Matrix (Fin N) (Fin N) K)) hst
  · obtain ⟨σ, ψ, hψ, hcomm⟩ := h α hα
    refine ⟨σ, c.toAddEquiv.symm.trans (ψ.trans c.toAddEquiv), ?_, ?_⟩
    · intro a v
      simp [hψ]
    · intro s v
      obtain ⟨w, rfl⟩ := c.surjective v
      simp only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_toAddEquiv_symm,
        LinearEquiv.symm_apply_apply, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe]
      show (endToMatrix c (φ (α s) : Module.End K V)).mulVec (c (ψ (c.symm (c w)))) =
        c (ψ (c.symm ((endToMatrix c (φ s : Module.End K V)).mulVec (c w))))
      rw [LinearEquiv.symm_apply_apply, endToMatrix_mulVec, endToMatrix_mulVec,
        LinearEquiv.symm_apply_apply, hcomm]

/-- Transport of a linear model along an isomorphism of groups. -/
theorem nonempty_linearModel_of_mulEquiv {S S' : Type*} [Group S] [Group S'] (e : S ≃* S')
    {N : ℕ} {K : Type} [Field K] (D : LinearModel S N K) : Nonempty (LinearModel S' N K) := by
  obtain ⟨Γ, hΓ, hsl⟩ := D.semilin
  refine ⟨⟨D.ρ.comp e.symm.toMonoidHom, ?_, Γ.comap (MulAut.congr e.symm).toMonoidHom, ?_, ?_⟩⟩
  · intro a b hab
    exact e.symm.injective (D.inj hab)
  · rw [Subgroup.index_comap_of_surjective _ (MulAut.congr e.symm).surjective]
    exact hΓ
  · intro α' hα'
    obtain ⟨σ, ψ, hψ, hc⟩ := hsl _ hα'
    refine ⟨σ, ψ, hψ, fun s' v => ?_⟩
    have := hc (e.symm s') v
    simpa [MulAut.congr_apply] using this

end NikolovSegal.MS
