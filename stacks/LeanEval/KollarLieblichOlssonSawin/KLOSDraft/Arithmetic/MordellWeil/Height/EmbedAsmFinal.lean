module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeInjective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult9
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.FiniteDim
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# The final assembly of `AV-poly` (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {L : Type u} [Field L]

/-- A representative of the projective point of a coordinate vector is again a coordinate
vector. -/
theorem mk_rep_mem_coordSet {Y : Scheme.{u}} (z : SpecL L ⟶ Y) (M : Y.Modules)
    [IsInvertibleModule Y M] {κ : Type*} (σ : κ → Γ(M, ⊤)) {v : κ → L}
    (hv : v ∈ CoordSet z M σ) (hv0 : v ≠ 0) :
    (Projectivization.mk L v hv0).rep ∈ CoordSet z M σ := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep L v hv0
  rw [← ha]
  exact CoordSet.smul_mem z M hv a.ne_zero

/-- The easy converse of `X_pow_mem_of_noCommonZero`: if `X_i^m ∈ (F) + J` for all `i`, then the
`F_j` have no common zero on `V(J) \ {0}` over `L̄`. -/
theorem exists_aeval_ne_zero_of_X_pow_mem {κ ι' : Type*} (J : Ideal (MvPolynomial ι' L))
    (F : κ → MvPolynomial ι' L) (m : ℕ)
    (h : ∀ i, (MvPolynomial.X i : MvPolynomial ι' L) ^ m ∈ Ideal.span (Set.range F) ⊔ J)
    (v : ι' → AlgebraicClosure L) (hv : v ≠ 0) (hJ : ∀ p ∈ J, MvPolynomial.aeval v p = 0) :
    ∃ j, MvPolynomial.aeval v (F j) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hv
  funext i
  have hker : Ideal.span (Set.range F) ⊔ J ≤ RingHom.ker (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hcon j
    · intro p hp
      exact hJ p hp
  have := hker (h i)
  have h2 : (MvPolynomial.aeval (R := L) v) ((MvPolynomial.X i : MvPolynomial ι' L) ^ m) = 0 := this
  rw [map_pow, MvPolynomial.aeval_X] at h2
  exact pow_eq_zero_iff'.1 h2 |>.1

/-- Compatibility of the morphism to `ℙ^r` with coordinates, in the form needed for injectivity. -/
theorem comp_toProjectiveSpaceOver_eq_ptOfCoords {X : Scheme.{u}} {r : ℕ} (M : X.Modules)
    [IsInvertibleModule X M] (t : Fin (r + 1) → Γ(M, ⊤))
    (ht : Stacks.ProjectiveFromSections.GeneratesStalks t) (f : X ⟶ SpecL L)
    (z : SpecL L ⟶ X) (hz : z ≫ f = 𝟙 _) (v : Fin (r + 1) → L) (hv : v ∈ CoordSet z M t) :
    ∃ hc : v ≠ 0, z ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceOver t ht f =
      ptOfCoords v hc := by
  obtain ⟨φ, rfl⟩ := hv
  exact comp_toProjectiveSpaceOver_sections M t ht f z hz φ

/-- **The ideal form of `AV-poly`.** -/
theorem exists_embedding_ideal [CharZero L] (A : Over (Spec (.of L))) [GrpObj A]
    [IsAbelianVariety L A] :
    ∃ (Idx : Type) (_ : Fintype Idx)
      (emb : Additive (𝟙_ (Over (Spec (.of L))) ⟶ A) → Projectivization L (Idx → L)),
      Function.Injective emb ∧
      (∃ J : Ideal (MvPolynomial Idx L), (∀ p ∈ J, ∀ n, MvPolynomial.homogeneousComponent n p ∈ J) ∧
        (∀ x, ∀ p ∈ J, MvPolynomial.eval (emb x).rep p = 0) ∧
        ∃ F : Idx → MvPolynomial Idx L, (∀ j, (F j).IsHomogeneous 4) ∧
          (∃ e : ℕ, ∀ i, (MvPolynomial.X i : MvPolynomial Idx L) ^ e ∈
            Ideal.span (Set.range F) ⊔ J) ∧
          ∀ x, ∃ c : L, c ≠ 0 ∧ c • (emb (2 • x)).rep =
            fun j => MvPolynomial.eval (emb x).rep (F j)) ∧
      (∃ J : Ideal (MvPolynomial (Idx × Idx) L),
        (∀ p ∈ J, ∀ n, MvPolynomial.homogeneousComponent n p ∈ J) ∧
        (∀ x y, ∀ p ∈ J, MvPolynomial.eval (segreVec (emb x).rep (emb y).rep) p = 0) ∧
        ∃ F : Idx × Idx → MvPolynomial (Idx × Idx) L, (∀ j, (F j).IsHomogeneous 2) ∧
          (∃ e : ℕ, ∀ i, (MvPolynomial.X i : MvPolynomial (Idx × Idx) L) ^ e ∈
            Ideal.span (Set.range F) ⊔ J) ∧
          ∀ x y, ∃ c : L, c ≠ 0 ∧
            c • segreVec (emb (x + y)).rep (emb (x - y)).rep =
              fun j => MvPolynomial.eval (segreVec (emb x).rep (emb y).rep) (F j)) := by
  classical
  obtain ⟨ℒ, hinv, hamp, hsym⟩ := exists_symmetric_ample A
  haveI : IsProper A.hom := inferInstance
  haveI : LocallyOfFiniteType A.hom := inferInstance
  haveI hinv2 := isInvertibleModule_extProd A ℒ
  have hamp2 := isAmple_extProd A ℒ hamp
  haveI : IsProper (A ⊗ A).hom := inferInstance
  obtain ⟨N₁, hN₁⟩ := core.{u, 0} (L := L) A.hom ℒ hamp ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left 4 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := core.{u, 0} (L := L) (A ⊗ A).hom (extProd A ℒ) hamp2 (sumDiff A).left 2
    (by norm_num)
  obtain ⟨d₀, hd₀1, hd₀⟩ := exists_injective_toProjectiveSpaceOver_points ℒ hamp
  obtain ⟨N₃, hN₃⟩ := EmbedMult.exists_basepointfree ℒ hamp
  set a : ℕ := max (max N₁ N₂) (max (max d₀ N₃) 1) with ha_def
  have ha1 : N₁ ≤ a := by omega
  have ha2 : N₂ ≤ a := by omega
  have ha3 : N₃ ≤ a := by omega
  have ha4 : d₀ ≤ a := by omega
  obtain ⟨r, t, ht, -, hinj⟩ := hd₀ a ha4
  haveI : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  haveI hcoh : (tensorPowModule A.left ℒ (a : ℤ)).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible A.left _
  haveI : FiniteDimensional L
      (Stacks.Bertini.globalSections L A.hom (tensorPowModule A.left ℒ (a : ℤ))) :=
    KLOS.Serre.finiteDimensional_globalSections A.hom _
  let b := Module.finBasis L
    (Stacks.Bertini.globalSections L A.hom (tensorPowModule A.left ℒ (a : ℤ)))
  let σ : Fin (r + 1) ⊕ Fin (Module.finrank L
      (Stacks.Bertini.globalSections L A.hom (tensorPowModule A.left ℒ (a : ℤ)))) →
      Stacks.Bertini.globalSections L A.hom (tensorPowModule A.left ℒ (a : ℤ)) :=
    Sum.elim (fun i => (show ↑(Stacks.Bertini.globalSections L A.hom
      (tensorPowModule A.left ℒ (a : ℤ))) from t i)) (fun j => b j)
  have hσ : Submodule.span L (Set.range σ) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← b.span_eq]
    exact Submodule.span_mono (fun _ ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩)
  have hbpf : ∀ x : A.left, ∃ s : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤),
      x ∈ nonvanishingLocus (tensorPowModule A.left ℒ (a : ℤ)) s := hN₃ a ha3
  have hgen : Stacks.ProjectiveFromSections.GeneratesStalks
      (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))) :=
    generatesStalks_of_span_basepointfree A.hom _ hbpf σ hσ
  -- the isomorphisms
  obtain ⟨θ₁⟩ := nonempty_pullback_zpow_iso_tensorPow_pow A ℒ hsym 2 (a : ℤ)
  have hexp : (((4 * a : ℕ) : ℤ)) = (a : ℤ) * (2 * 2) := by push_cast; ring
  let θ₁' : (Scheme.Modules.pullback ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left).obj
      (tensorPowModule A.left ℒ (a : ℤ)) ≅ tensorPowModule A.left ℒ ((4 * a : ℕ) : ℤ) :=
    θ₁ ≪≫ eqToIso (by rw [hexp])
  obtain ⟨θ₂⟩ := nonempty_pullback_sumDiff_iso_tensorPow A ℒ hsym a
  obtain ⟨J₁, P₁, hJ₁h, hP₁h, hJ₁id, hJ₁v, hJ₁r⟩ := hN₁ a ha1 σ hσ θ₁'
  obtain ⟨σ₂, hσ₂, hext⟩ := exists_segre_family A ℒ a σ hσ
  obtain ⟨J₂, P₂, hJ₂h, hP₂h, hJ₂id, hJ₂v, hJ₂r⟩ := hN₂ a ha2 σ₂ hσ₂ θ₂
  have hz : ∀ x : Additive (𝟙_ (Over (Spec (.of L))) ⟶ A),
      (ptOf A x).left ≫ A.hom = 𝟙 (SpecL L) := fun x => Over.w (ptOf A x)
  have hne : ∀ x : Additive (𝟙_ (Over (Spec (.of L))) ⟶ A), ∃ v : Fin (r + 1) ⊕ Fin (Module.finrank L
      (Stacks.Bertini.globalSections L A.hom (tensorPowModule A.left ℒ (a : ℤ)))) → L,
      v ∈ CoordSet (ptOf A x).left (tensorPowModule A.left ℒ (a : ℤ))
        (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))) ∧ v ≠ 0 := by
    intro x
    obtain ⟨v, hv⟩ := CoordSet.nonempty (ptOf A x).left (tensorPowModule A.left ℒ (a : ℤ))
      (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤)))
    exact ⟨v, hv, CoordSet.ne_zero _ _ hgen hv⟩
  choose rep hrep hrep0 using hne
  let emb : Additive (𝟙_ (Over (Spec (.of L))) ⟶ A) → Projectivization L _ :=
    fun x => Projectivization.mk L (rep x) (hrep0 x)
  have hemb : ∀ x, (emb x).rep ∈ CoordSet (ptOf A x).left (tensorPowModule A.left ℒ (a : ℤ))
      (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))) := fun x =>
    mk_rep_mem_coordSet _ _ _ (hrep x) (hrep0 x)
  refine ⟨Fin (r + 1) ⊕ Fin (Module.finrank L
    (Stacks.Bertini.globalSections L A.hom (tensorPowModule A.left ℒ (a : ℤ)))),
    inferInstance, emb, ?_, ?_, ?_⟩
  · intro x y hxy
    have hvx := hemb x
    have hvy : (emb x).rep ∈ CoordSet (ptOf A y).left (tensorPowModule A.left ℒ (a : ℤ))
        (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))) := by
      rw [hxy]; exact hemb y
    have hres : ∀ {z : SpecL L ⟶ A.left}, (emb x).rep ∈ CoordSet z
        (tensorPowModule A.left ℒ (a : ℤ))
        (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))) →
        (fun i => (emb x).rep (Sum.inl i)) ∈ CoordSet z (tensorPowModule A.left ℒ (a : ℤ)) t := by
      rintro z ⟨φ, hφ⟩
      exact ⟨φ, by funext i; exact congrFun hφ (Sum.inl i)⟩
    obtain ⟨hc1, h1⟩ := comp_toProjectiveSpaceOver_eq_ptOfCoords _ t ht A.hom _ (hz x) _
      (hres hvx)
    obtain ⟨hc2, h2⟩ := comp_toProjectiveSpaceOver_eq_ptOfCoords _ t ht A.hom _ (hz y) _
      (hres hvy)
    have : ptOf A x = ptOf A y :=
      hinj (show (ptOf A x).left ≫ _ = (ptOf A y).left ≫ _ from h1.trans h2.symm)
    exact Additive.toMul.injective this
  · refine ⟨J₁, hJ₁h, fun x p hp => hJ₁v _ (hz x) _ (hemb x) p hp, P₁, hP₁h, hJ₁id,
      fun x => ?_⟩
    have hz2 : (ptOf A (2 • x)).left =
        (ptOf A x).left ≫ ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left := by
      rw [ptOf_two_nsmul]; rfl
    have hw : (emb (2 • x)).rep ∈ CoordSet
        ((ptOf A x).left ≫ ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left) (tensorPowModule A.left ℒ (a : ℤ))
        (fun i => (σ i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))) := by
      rw [← hz2]; exact hemb _
    exact hJ₁r _ (hz x) _ (hemb x) _ hw
  · have hseg : ∀ x y : Additive (𝟙_ (Over (Spec (.of L))) ⟶ A),
        segreVec (emb x).rep (emb y).rep ∈ CoordSet (lift (ptOf A x) (ptOf A y)).left
          (tensorPowModule (A ⊗ A).left (extProd A ℒ) (a : ℤ))
          (fun p => (σ₂ p : Γ(tensorPowModule (A ⊗ A).left (extProd A ℒ) (a : ℤ), ⊤))) :=
      fun x y => hext (ptOf A x) (ptOf A y) _ (hemb x) _ (hemb y)
    have hzz : ∀ x y : Additive (𝟙_ (Over (Spec (.of L))) ⟶ A),
        (lift (ptOf A x) (ptOf A y)).left ≫ (A ⊗ A).hom = 𝟙 (SpecL L) :=
      fun x y => Over.w _
    refine ⟨J₂, hJ₂h, fun x y p hp => hJ₂v _ (hzz x y) _ (hseg x y) p hp, P₂, hP₂h, hJ₂id,
      fun x y => ?_⟩
    have hz2 : (lift (ptOf A (x + y)) (ptOf A (x - y))).left =
        (lift (ptOf A x) (ptOf A y)).left ≫ (sumDiff A).left := by
      rw [lift_ptOf_add_sub]; rfl
    have hw := hseg (x + y) (x - y)
    rw [hz2] at hw
    exact hJ₂r _ (hzz x y) _ (hseg x y) _ hw

end KLOS.MordellWeil.Height.Asm

end
