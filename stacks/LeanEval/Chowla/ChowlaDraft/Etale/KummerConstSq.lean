module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
public import LeanEval.Chowla.ChowlaDraft.Etale.SplitCoverSections
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticSplit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Kummer sheaf of a square is the constant sheaf

If `G` becomes the square of a unit in `k[x][1/G]` (and `char k ≠ 2`) then the double cover `y² = G`
is split, `π_* π⁻¹ Λ ≅ Λ ⊞ Λ` with the unit the diagonal, so `L_G = coker (Λ ⟶ Λ ⊞ Λ) ≅ Λ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace Kummer

open CategoryTheory.Limits in
/-- The cokernel of the diagonal `T ⟶ T ⊞ T` is `T`. -/
theorem nonempty_cokernel_biprod_lift_id_iso {C : Type*} [Category C] [Abelian C] (T : C) :
    Nonempty (cokernel (biprod.lift (𝟙 T) (𝟙 T)) ≅ T) := by
  have w : biprod.lift (𝟙 T) (𝟙 T) ≫ (biprod.fst - biprod.snd) = 0 := by
    simp [Preadditive.comp_sub]
  refine ⟨IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (CokernelCofork.IsColimit.ofπ (f := biprod.lift (𝟙 T) (𝟙 T)) (biprod.fst - biprod.snd) w
      (fun {Z'} g' hg' => biprod.inl ≫ g') (fun {Z'} g' hg' => ?_) (fun {Z'} g' hg' m hm => ?_))⟩
  · have h1 : biprod.inl ≫ g' + biprod.inr ≫ g' = 0 := by
      have := hg'
      rw [biprod.lift_eq, Preadditive.add_comp] at this
      simpa using this
    have h2 : biprod.inr ≫ g' = - (biprod.inl ≫ g') := eq_neg_of_add_eq_zero_right h1
    have h3 : g' = biprod.fst ≫ biprod.inl ≫ g' + biprod.snd ≫ biprod.inr ≫ g' := by
      simp only [← Category.assoc]
      rw [← Preadditive.add_comp, biprod.total, Category.id_comp]
    show (biprod.fst - biprod.snd) ≫ biprod.inl ≫ g' = g'
    rw [Preadditive.sub_comp]
    conv_rhs => rw [h3, h2]
    simp [Preadditive.comp_neg, sub_eq_add_neg]
  · rw [← hm]
    simp [Preadditive.sub_comp]

open CategoryTheory.Limits in
/-- **Sheaf side of a split cover**, for general coefficients `ZMod N`: if `π : Y ⟶ X` has two
open-immersion sections `i₁ i₂` with `Y = i₁(X) ⊔ i₂(X)`, then `π_* π⁻¹ T ≅ T ⊞ T` with the
adjunction unit the diagonal. -/
theorem exists_iso_unit_eq_biprod_lift_of_split' (N : ℕ) {X Y : Scheme.{u}} (g : Y ⟶ X)
    (i₁ i₂ : X ⟶ Y) [IsOpenImmersion i₁] [IsOpenImmersion i₂] (h₁ : i₁ ≫ g = 𝟙 _)
    (h₂ : i₂ ≫ g = 𝟙 _) [IsIso (Limits.coprod.desc i₁ i₂)]
    (T : EtaleModules.{u, 0} (ZMod N) X) :
    ∃ e : (etaleModuleDirectImage.{u, 0} (ZMod N) g).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod N) g).obj T) ≅ T ⊞ T,
      (etaleModuleInverseImageAdj.{u, 0} (ZMod N) g).unit.app T ≫ e.hom =
        Limits.biprod.lift (𝟙 _) (𝟙 _) := by
  set Λ := ZMod N
  set η := (etaleModuleInverseImageAdj.{u, 0} Λ g).unit.app T
  set A := (etaleModuleInverseImage.{u, 0} Λ g).obj T
  haveI := isIso_unit_comp_splitRestrictionMap g i₁ h₁ Λ T
  haveI := isIso_unit_comp_splitRestrictionMap g i₂ h₂ Λ T
  haveI := isIso_splitRestrictionMap_biprod_lift g i₁ i₂ h₁ h₂ Λ A
  refine ⟨asIso (Limits.biprod.lift (splitRestrictionMap g i₁ h₁ Λ A)
      (splitRestrictionMap g i₂ h₂ Λ A)) ≪≫
    Limits.biprod.mapIso (asIso (η ≫ splitRestrictionMap g i₁ h₁ Λ A)).symm
      (asIso (η ≫ splitRestrictionMap g i₂ h₂ Λ A)).symm, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Limits.biprod.mapIso_hom, Iso.symm_hom, asIso_inv]
  rw [← Category.assoc, Limits.biprod.comp_lift, Limits.biprod.lift_map,
    IsIso.hom_inv_id, IsIso.hom_inv_id]
  rfl

/-- If `2` is invertible, `A[Y]/(Y² - 1) ≃ₐ[A] A × A`. -/
theorem nonempty_algEquiv_prod_one {A : Type u} [CommRing A] (h2 : IsUnit (2 : A)) :
    Nonempty (QuadraticCover.Ring (1 : A) ≃ₐ[A] A × A) := by
  by_cases hA : Nontrivial A
  · obtain ⟨v, hv⟩ := h2
    have h : 2 * ((v⁻¹ : Aˣ) : A) = 1 := by rw [← hv]; simp
    exact QuadraticCover.nonempty_algEquiv_prod (1 : A) (b := ((v⁻¹ : Aˣ) : A))
      (by linear_combination (2 * ((v⁻¹ : Aˣ) : A) + 1) * h)
  · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    haveI : Subsingleton (QuadraticCover.Ring (1 : A)) := Module.subsingleton A _
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
              left_inv := fun _ => Subsingleton.elim _ _,
              right_inv := fun _ => Subsingleton.elim _ _,
              map_mul' := fun _ _ => Subsingleton.elim _ _,
              map_add' := fun _ _ => Subsingleton.elim _ _,
              commutes' := fun _ => Subsingleton.elim _ _ }⟩

/-- If `G` is a square of a unit of `k[x][1/G]`, the cover `y² = G` of `U_G` is split
(`k[x][1/G][y]/(y² - G) ≅ k[x][1/G] × k[x][1/G]`, `2` invertible), hence
`L_G = coker (Λ ⟶ π_*π⁻¹Λ) = coker (Λ ⟶ Λ ⊕ Λ) ≅ Λ`. -/
theorem nonempty_kummerSheaf_iso_constSheaf_of_sq (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin n) k) (u : (PrincipalOpenRing k n G)ˣ)
    (hu : algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G =
      (u : PrincipalOpenRing k n G) ^ 2) :
    Nonempty (kummerSheaf k ℓ G hk ≅ constSheaf ℓ (U k G)) := by
  have hGG : algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G =
      1 * (u : PrincipalOpenRing k n G) ^ 2 := by rw [one_mul]; exact hu
  obtain ⟨e⟩ := nonempty_algEquiv_prod_one (isUnit_two k G hk)
  obtain ⟨i₁, i₂, _, _, h₁, h₂, _⟩ := QuadraticCover.exists_sections_of_algEquiv_prod e
  obtain ⟨e', he⟩ := exists_iso_unit_eq_biprod_lift_of_split' ℓ _ i₁ i₂ h₁ h₂
    (constSheaf ℓ (U k G))
  obtain ⟨c⟩ := nonempty_cokernel_biprod_lift_id_iso (constSheaf ℓ (U k G))
  let K : EtaleModules.{u, 0} (ZMod ℓ) (U k G) := constSheaf ℓ (U k G)
  let c1 : Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ)
      (QuadraticCover.coverHom (1 : PrincipalOpenRing k n G))).unit.app K) ≅ K :=
    Limits.cokernel.mapIso _ _ (Iso.refl _) e' (by simpa using he) ≪≫ c
  exact ⟨(cokernelUnitCoverSqIso ℓ (G := (1 : PrincipalOpenRing k n G)) u hGG K).symm ≪≫ c1⟩

end Kummer
end ChowlaDraft
