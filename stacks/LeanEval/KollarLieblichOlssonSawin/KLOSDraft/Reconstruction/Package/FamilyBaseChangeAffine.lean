module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyDefs

set_option maxSynthPendingDepth 3

/-!
# Base change of independent functions on an affine scheme along a field extension

If `V` is affine over `Spec κ` and `f₁, …, fₙ ∈ Γ(V, 𝒪_V)` are `κ`-linearly independent, then on
any base change `W = V ×_κ Spec K` along a field extension the functions `Σ yᵢ fᵢ` are nonzero for
every nonzero `y ∈ Kⁿ`: they read `Σ yᵢ ⊗ fᵢ` in `K ⊗_κ Γ(V, 𝒪_V)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

/-- Over a field `κ`, `Σ yᵢ ⊗ fᵢ ≠ 0` in `K ⊗_κ A` when the `fᵢ` are `κ`-independent and `y ≠ 0`. -/
theorem sum_tmul_ne_zero {κ K A : Type*} [Field κ] [Field K] [CommRing A] [Algebra κ K]
    [Algebra κ A] {n : ℕ} {f : Fin n → A} (hf : LinearIndependent κ f) {y : Fin n → K}
    (hy : y ≠ 0) : ∑ i, y i ⊗ₜ[κ] f i ≠ 0 := by
  have h := Module.Flat.linearIndependent_one_tmul (S := K) hf
  rw [Fintype.linearIndependent_iff] at h
  intro h0
  refine hy (funext fun i => h y ?_ i)
  simpa [TensorProduct.smul_tmul'] using h0

/-- On an affine scheme `V`, the inverse of `V.isoSpec` acts on global sections as
`(ΓSpecIso Γ(V, ⊤)).inv`. -/
theorem isoSpec_inv_appTop_apply (V : Scheme.{u}) [IsAffine V] (x : Γ(V, ⊤)) :
    V.isoSpec.inv.appTop x = (Scheme.ΓSpecIso Γ(V, ⊤)).inv x := by
  have h : V.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(V, ⊤)).inv := by
    rw [← Iso.hom_comp_eq_id, ← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rw [h]

/-- A morphism `V ⟶ Spec κ` out of an affine scheme is `V.isoSpec.hom` followed by `Spec` of
the structure map. -/
theorem isoSpec_hom_comp_Spec_map_algOf {κ : Type u} [Field κ] (V : Scheme.{u}) [IsAffine V]
    (g : V ⟶ Spec (.of κ)) :
    V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algOf g)) = g := by
  refine ext_of_isAffine ?_
  rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop,
    ← cancel_epi (Scheme.ΓSpecIso (.of κ)).inv, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- **The affine case.** On an affine `V` over `Spec κ`, `κ`-independent functions `fᵢ` stay
independent after base change to a field extension: `Σ yᵢ fᵢ ≠ 0` on `V ×_κ Spec K` for `y ≠ 0`. -/
theorem sum_appTop_mul_ne_zero_of_isPullback {κ : Type u} [Field κ] {V : Scheme.{u}} [IsAffine V]
    {g : V ⟶ Spec (.of κ)} {n : ℕ} {f : Fin n → Γ(V, ⊤)}
    (hf : ∀ c : Fin n → κ, ∑ i, algOf g (c i) * f i = 0 → c = 0)
    {K : Type u} [Field K] (j : Spec (.of K) ⟶ Spec (.of κ))
    {W : Scheme.{u}} (q : W ⟶ V) (r : W ⟶ Spec (.of K)) (h : IsPullback q r g j)
    (y : Fin n → K) (hy : y ≠ 0) :
    ∑ i, r.appTop ((Scheme.ΓSpecIso (.of K)).inv (y i)) * q.appTop (f i) ≠ 0 := by
  letI : Algebra κ Γ(V, ⊤) := (algOf g).toAlgebra
  letI : Algebra κ K := (Spec.preimage j).hom.toAlgebra
  have hP := CommRingCat.isPushout_tensorProduct κ K Γ(V, ⊤)
  set inl := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := κ) (A := K)
    (B := Γ(V, ⊤)))
  set inr := CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := κ) (A := K)
    (B := Γ(V, ⊤))).toRingHom
  have hj : Spec.map (CommRingCat.ofHom (algebraMap κ K)) = j := Spec.map_preimage j
  have hg : V.isoSpec.inv ≫ g = Spec.map (CommRingCat.ofHom (algebraMap κ Γ(V, ⊤))) := by
    rw [Iso.inv_comp_eq]; exact (isoSpec_hom_comp_Spec_map_algOf V g).symm
  have hcomm : (Spec.map inr ≫ V.isoSpec.inv) ≫ g = Spec.map inl ≫ j := by
    rw [Category.assoc, hg, ← hj, ← Spec.map_comp, ← Spec.map_comp, hP.w]
  set ℓ := h.lift _ _ hcomm
  have hlq : ℓ ≫ q = Spec.map inr ≫ V.isoSpec.inv := h.lift_fst _ _ _
  have hlr : ℓ ≫ r = Spec.map inl := h.lift_snd _ _ _
  have hnat : ∀ {R S : CommRingCat} (φ : R ⟶ S) (a : R),
      (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv a) = (Scheme.ΓSpecIso S).inv (φ a) := by
    intro R S φ a
    exact (congrArg (fun ψ => ψ.hom a) (Scheme.ΓSpecIso_inv_naturality φ)).symm
  have hA : ∀ a : K, (Scheme.ΓSpecIso _).hom (ℓ.appTop (r.appTop ((Scheme.ΓSpecIso (.of K)).inv a)))
      = inl a := by
    intro a
    have : ℓ.appTop (r.appTop ((Scheme.ΓSpecIso (.of K)).inv a)) =
        (ℓ ≫ r).appTop ((Scheme.ΓSpecIso (.of K)).inv a) := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [this, hlr, hnat, Iso.inv_hom_id_apply]
  have hB : ∀ x : Γ(V, ⊤), (Scheme.ΓSpecIso _).hom (ℓ.appTop (q.appTop x)) = inr x := by
    intro x
    have : ℓ.appTop (q.appTop x) = (ℓ ≫ q).appTop x := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [this, hlq, Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).hom ((Spec.map inr).appTop (V.isoSpec.inv.appTop x)) = _
    rw [isoSpec_inv_appTop_apply]
    erw [hnat inr x]
    exact Iso.inv_hom_id_apply _ _
  have hli : LinearIndependent κ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := hf c (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc)
    exact fun i => congrFun this i
  intro h0
  have h1 := congrArg (fun z => (Scheme.ΓSpecIso _).hom (ℓ.appTop z)) h0
  simp only [map_sum, map_mul, map_zero, hA, hB] at h1
  refine sum_tmul_ne_zero hli hy ?_
  simpa [inl, inr, Algebra.TensorProduct.tmul_mul_tmul] using h1

end KLOS.Family

end
