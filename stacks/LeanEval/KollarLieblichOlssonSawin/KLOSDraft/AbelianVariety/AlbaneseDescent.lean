module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.AlgebraicGeometry.PullbackCarrier

set_option maxSynthPendingDepth 3

/-!
# Descent of a morphism that is constant on the fibres of `u` with `u_* O = O` (node AV-E4)

`u : H ⟶ P` a surjective closed map with `Γ(P, V) ≅ Γ(H, u⁻¹ V)` for all opens `V` and `Φ : H ⟶ A`
a morphism to a separated scheme, constant on the (set-theoretic) fibres of `u`.  Then `Φ = u ≫ h`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.AV

/-- A morphism into an affine scheme can be corrected through a morphism that is an isomorphism on
global sections. -/
theorem exists_comp_eq_of_isIso_appTop {X Y W : Scheme.{u}} [IsAffine W] (g : X ⟶ Y)
    [IsIso g.appTop] (f : X ⟶ W) : ∃ k : Y ⟶ W, g ≫ k = f := by
  let r : Γ(W, ⊤) ⟶ Γ(Y, ⊤) := f.appTop ≫ inv g.appTop
  refine ⟨(ΓSpec.adjunction.homEquiv Y (op Γ(W, ⊤)) r.op) ≫ W.isoSpec.inv, ?_⟩
  apply ext_of_isAffine
  have h1 : W.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(W, ⊤)).hom = 𝟙 _ := by
    have : (W.isoSpec.hom ≫ W.isoSpec.inv).appTop = 𝟙 _ := by simp
    rw [Scheme.Hom.comp_appTop] at this
    simpa [Scheme.isoSpec, Scheme.toSpecΓ_appTop] using this
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ΓSpec_adjunction_homEquiv_eq]
  simp only [Category.assoc, r]
  rw [reassoc_of% h1]
  simp

section Local

variable {H P A : Scheme.{u}} (f : H ⟶ P) (Φ : H ⟶ A)

/-- Local solution around a point `p`: an open neighbourhood `V` of `p` and `k : V ⟶ A` with
`f|_{f⁻¹V} ≫ k = Φ|_{f⁻¹ V}`. -/
theorem exists_local [A.IsSeparated] [Surjective f] (hcl : IsClosedMap f)
    (hdesc : ∀ y : P, ∃ N : P.Opens, y ∈ N ∧ ∀ V : P.Opens, V ≤ N → IsAffineOpen V →
      ∀ W : A.Opens, IsAffineOpen W →
      ∀ Φ' : (f ⁻¹ᵁ V : Scheme) ⟶ (W : Scheme), Φ' ≫ Scheme.Opens.ι W = (f ⁻¹ᵁ V).ι ≫ Φ →
        ∃ k : (V : Scheme) ⟶ (W : Scheme), (f ∣_ V) ≫ k = Φ')
    (hconst : ∀ x x' : H, f x = f x' → Φ x = Φ x') (p : P) :
    ∃ (V : P.Opens) (k : (V : Scheme) ⟶ A), p ∈ V ∧ (f ∣_ V) ≫ k = (f ⁻¹ᵁ V).ι ≫ Φ := by
  obtain ⟨x, rfl⟩ := Surjective.surj (f := f) p
  obtain ⟨W, hW, hxW, -⟩ := (Opens.isBasis_iff_nbhd.mp A.isBasis_affineOpens)
    (show Φ x ∈ (⊤ : A.Opens) from trivial)
  let Z : Set H := (Φ ⁻¹ᵁ W : Set H)ᶜ
  have hZ : IsClosed Z := (Φ ⁻¹ᵁ W).isOpen.isClosed_compl
  let V₀ : P.Opens := ⟨(f '' Z)ᶜ, (hcl Z hZ).isOpen_compl⟩
  have hpV : f x ∈ V₀ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (by simpa [hconst y x hyx] using hxW)
  obtain ⟨N, hxN, hN⟩ := hdesc (f x)
  obtain ⟨V, hVaff, hxV, hVle⟩ := (Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens)
    (show f x ∈ V₀ ⊓ N from ⟨hpV, hxN⟩)
  have hsub : (f ⁻¹ᵁ V : Set H) ⊆ (Φ ⁻¹ᵁ W : Set H) := by
    intro y hy
    by_contra hy'
    exact (hVle.trans inf_le_left (show f y ∈ V from hy)) ⟨y, hy', rfl⟩
  have : IsAffine (W : Scheme) := hW
  have hrange : Set.range ((f ⁻¹ᵁ V).ι ≫ Φ) ⊆ Set.range (Scheme.Opens.ι W) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hsub y.2
  let Φ' : (f ⁻¹ᵁ V : Scheme) ⟶ (W : Scheme) := IsOpenImmersion.lift (Scheme.Opens.ι W) _ hrange
  have hΦ' : Φ' ≫ (Scheme.Opens.ι W) = (f ⁻¹ᵁ V).ι ≫ Φ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨k, hk⟩ := hN V (hVle.trans inf_le_right) hVaff W hW Φ' hΦ'
  exact ⟨V, k ≫ (Scheme.Opens.ι W), hxV, by rw [reassoc_of% hk, hΦ']⟩

/-- Compatibility of a local solution with arbitrary test morphisms over `V`. -/
theorem comp_eq_of_local (V : P.Opens) (k : (V : Scheme) ⟶ A)
    (hk : (f ∣_ V) ≫ k = (f ⁻¹ᵁ V).ι ≫ Φ) {Z : Scheme.{u}} (z : Z ⟶ H) (v : Z ⟶ (V : Scheme))
    (h : z ≫ f = v ≫ V.ι) : z ≫ Φ = v ≫ k := by
  have hr : Set.range z ⊆ Set.range (f ⁻¹ᵁ V).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f (z y) ∈ V
    have : f (z y) = V.ι (v y) := by
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    rw [this]
    exact (v y).2
  let z' : Z ⟶ (f ⁻¹ᵁ V : Scheme) := IsOpenImmersion.lift (f ⁻¹ᵁ V).ι z hr
  have hz : z' ≫ (f ⁻¹ᵁ V).ι = z := IsOpenImmersion.lift_fac _ _ _
  have hv : z' ≫ (f ∣_ V) = v := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hz, h]
  rw [← hz, Category.assoc, ← hk, ← hv, Category.assoc]

end Local

section Glue

variable {H P A : Scheme.{u}} (f : H ⟶ P) (Φ : H ⟶ A)

/-- **Descent of a morphism constant on the fibres of `f` with `f_* O = O`.** -/
theorem exists_comp_eq_of_local_descent [A.IsSeparated] [IsReduced P] [Surjective f]
    (hcl : IsClosedMap f)
    (hdesc : ∀ y : P, ∃ N : P.Opens, y ∈ N ∧ ∀ V : P.Opens, V ≤ N → IsAffineOpen V →
      ∀ W : A.Opens, IsAffineOpen W →
      ∀ Φ' : (f ⁻¹ᵁ V : Scheme) ⟶ (W : Scheme), Φ' ≫ Scheme.Opens.ι W = (f ⁻¹ᵁ V).ι ≫ Φ →
        ∃ k : (V : Scheme) ⟶ (W : Scheme), (f ∣_ V) ≫ k = Φ')
    (hconst : ∀ x x' : H, f x = f x' → Φ x = Φ x') : ∃ h : P ⟶ A, f ≫ h = Φ := by
  choose V k hpV hk using exists_local f Φ hcl hdesc hconst
  have hcov : IsOpenCover V := by
    rw [IsOpenCover, eq_top_iff]
    intro p _
    exact Opens.mem_iSup.2 ⟨p, hpV p⟩
  let 𝒰 := P.openCoverOfIsOpenCover V hcov
  have key : ∀ (x : P) {Z : Scheme.{u}} (z : Z ⟶ H) (v : Z ⟶ (V x : Scheme)),
      z ≫ f = v ≫ (V x).ι → z ≫ Φ = v ≫ k x := by
    intro x Z z v h
    exact comp_eq_of_local f Φ (V x) (k x) (hk x) z v h
  have hcompat : ∀ x y : P, pullback.fst (V x).ι (V y).ι ≫ k x = pullback.snd (V x).ι (V y).ι ≫ k y := by
    intro x y
    have : IsReduced (pullback (V x).ι (V y).ι) :=
      isReduced_of_isOpenImmersion (pullback.fst (V x).ι (V y).ι)
    refine ext_of_isDominant (pullback.snd f (pullback.fst (V x).ι (V y).ι ≫ (V x).ι)) ?_
    have h1 := key x (pullback.fst f (pullback.fst (V x).ι (V y).ι ≫ (V x).ι))
      (pullback.snd f (pullback.fst (V x).ι (V y).ι ≫ (V x).ι) ≫ pullback.fst (V x).ι (V y).ι)
      (by rw [Category.assoc]; exact pullback.condition)
    have h2 := key y (pullback.fst f (pullback.fst (V x).ι (V y).ι ≫ (V x).ι))
      (pullback.snd f (pullback.fst (V x).ι (V y).ι ≫ (V x).ι) ≫ pullback.snd (V x).ι (V y).ι)
      (by
        rw [Category.assoc, pullback.condition (f := f), pullback.condition (f := (V x).ι)])
    simp only [Category.assoc] at h1 h2 ⊢
    exact h1.symm.trans h2
  refine ⟨𝒰.glueMorphisms k hcompat, ?_⟩
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ f) _ _ fun i => ?_
  change pullback.fst f (V i).ι ≫ f ≫ 𝒰.glueMorphisms k hcompat = pullback.fst f (V i).ι ≫ Φ
  rw [← Category.assoc, pullback.condition, Category.assoc]
  have := Scheme.Cover.ι_glueMorphisms 𝒰 k hcompat i
  change (V i).ι ≫ 𝒰.glueMorphisms k hcompat = k i at this
  rw [this]
  exact (key i _ _ pullback.condition).symm

/-- **Descent of a morphism constant on the fibres of `f` with `f_* O = O`.** -/
theorem exists_comp_eq_of_fibre_const [A.IsSeparated] [IsReduced P] [Surjective f]
    (hcl : IsClosedMap f) (hO : ∀ U : P.Opens, IsIso (f.app U))
    (hconst : ∀ x x' : H, f x = f x' → Φ x = Φ x') : ∃ h : P ⟶ A, f ≫ h = Φ := by
  refine exists_comp_eq_of_local_descent f Φ hcl (fun y => ⟨⊤, trivial, ?_⟩) hconst
  intro V _ _ W hW Φ' _
  have : IsAffine (W : Scheme) := hW
  have : IsIso (f ∣_ V).appTop := by
    rw [morphismRestrict_appTop]
    have h2 : IsIso (H.presheaf.map (eqToHom (image_morphismRestrict_preimage f V ⊤)).op) :=
      Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hO _) h2
  exact exists_comp_eq_of_isIso_appTop (f ∣_ V) Φ'

end Glue


end KLOS.AV

end
