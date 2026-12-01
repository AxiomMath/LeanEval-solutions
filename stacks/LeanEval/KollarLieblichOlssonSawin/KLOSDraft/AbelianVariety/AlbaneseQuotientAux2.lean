module

public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseQuotientAux1

set_option maxSynthPendingDepth 3

/-!
# Descent along a finite flat Galois quotient of affine integral schemes (node AV-E1)

`g : X ⟶ V` a finite flat morphism of affine integral schemes, `V` normal, `G` acting faithfully on
`X` over `V` with `|G| = rank g`.  Then every `G`-invariant morphism `X ⟶ W` to an affine scheme
factors through `g`, and `G` acts transitively on the fibres of `g`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Pointwise

universe u

namespace KLOS.AV

/-- An endomorphism of a scheme, viewed as a morphism (so that it can be applied to points). -/
abbrev endHom {X : Scheme.{u}} (f : End X) : X ⟶ X := f.asHom

/-- Every ring map `Γ(W) ⟶ Γ(V)` with `W` affine is `appTop` of a morphism `V ⟶ W`. -/
theorem exists_hom_appTop_eq {V W : Scheme.{u}} [IsAffine W] (r : Γ(W, ⊤) ⟶ Γ(V, ⊤)) :
    ∃ k : V ⟶ W, k.appTop = r := by
  refine ⟨(ΓSpec.adjunction.homEquiv V (op Γ(W, ⊤)) r.op) ≫ W.isoSpec.inv, ?_⟩
  have h1 : W.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(W, ⊤)).hom = 𝟙 _ := by
    have : (W.isoSpec.hom ≫ W.isoSpec.inv).appTop = 𝟙 _ := by simp
    rw [Scheme.Hom.comp_appTop] at this
    simpa [Scheme.isoSpec, Scheme.toSpecΓ_appTop] using this
  rw [Scheme.Hom.comp_appTop, ΓSpec_adjunction_homEquiv_eq]
  rw [reassoc_of% h1]

section Action

variable {X : Scheme.{u}} (G : Type u) [Group G] (ρ : G →* End X)

/-- The left action of `G` on `Γ(X, ⊤)` induced by the (right) action `ρ` on `X`. -/
@[instance_reducible]
def sectionsAction : MulSemiringAction G Γ(X, ⊤) where
  smul γ b := (ρ γ⁻¹).asHom.appTop.hom b
  one_smul b := by
    change (ρ (1 : G)⁻¹).asHom.appTop.hom b = b
    simp [End.one_asHom]
  mul_smul γ δ b := by
    change (ρ (γ * δ)⁻¹).asHom.appTop.hom b = (ρ γ⁻¹).asHom.appTop.hom ((ρ δ⁻¹).asHom.appTop.hom b)
    rw [mul_inv_rev, map_mul, End.mul_asHom, Scheme.Hom.comp_appTop]
    rfl
  smul_zero γ := map_zero _
  smul_add γ a b := map_add _ _ _
  smul_one γ := map_one _
  smul_mul γ a b := map_mul _ _ _

theorem sectionsAction_smul (γ : G) (b : Γ(X, ⊤)) :
    letI := sectionsAction G ρ
    γ • b = (ρ γ⁻¹).asHom.appTop.hom b := rfl

end Action

section Affine

variable {X V : Scheme.{u}} [IsAffine X] [IsAffine V] [IsIntegral X] [IsIntegral V] [IsNormal V]
  (g : X ⟶ V) [IsFinite g] [Flat g] (G : Type u) [Group G] [Finite G] (ρ : G →* End X)

/-- For a finite flat morphism of affine schemes with integral target, the rank function is the
module rank of the ring of sections. -/
theorem finrank_eq_module_finrank [IsDomain Γ(V, ⊤)] (y : V) :
    letI : Algebra Γ(V, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
    g.finrank y = Module.finrank Γ(V, ⊤) Γ(X, ⊤) := by
  letI : Algebra Γ(V, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
  have hfin : Module.Finite Γ(V, ⊤) Γ(X, ⊤) := g.finite_appTop
  have hflat : Module.Flat Γ(V, ⊤) Γ(X, ⊤) := g.flat_appTop
  have hpb : IsPullback X.isoSpec.inv (Spec.map g.appTop) g V.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [← cancel_epi X.isoSpec.hom]
      simp only [Iso.hom_inv_id_assoc]
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun k ↦ k ≫ V.isoSpec.inv) (Scheme.isoSpec_hom_naturality g).symm⟩
  have e : V.isoSpec.inv (V.isoSpec.hom y) = y := by
    rw [← Scheme.Hom.comp_apply]; simp
  have h1 := Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb (V.isoSpec.hom y)
  rw [e] at h1
  rw [← h1]
  change (Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) Γ(X, ⊤)))).finrank _ = _
  refine (Scheme.Hom.finrank_SpecMap_algebraMap Γ(V, ⊤) Γ(X, ⊤) (V.isoSpec.hom y)).trans ?_
  have step : ∀ p : PrimeSpectrum Γ(V, ⊤),
      Module.rankAtStalk Γ(X, ⊤) p = Module.finrank Γ(V, ⊤) Γ(X, ⊤) := fun p => by
    rw [Module.rankAtStalk_eq]
    exact Ideal.finrank_fiber_eq_finrank _
  exact step _

theorem affine_galois_isGaloisGroup (hρ : ∀ γ, (ρ γ).asHom ≫ g = g)
    (hfaith : ∀ γ, (ρ γ).asHom = 𝟙 X → γ = 1) (y : V) (hcard : Nat.card G = g.finrank y) :
    letI := sectionsAction G ρ
    letI : Algebra Γ(V, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
    IsGaloisGroup G Γ(V, ⊤) Γ(X, ⊤) := by
  letI := sectionsAction G ρ
  letI : Algebra Γ(V, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
  have : IsDomain Γ(X, ⊤) := inferInstance
  have : IsDomain Γ(V, ⊤) := inferInstance
  have : IsIntegrallyClosed Γ(V, ⊤) := normal_globalSections V
  have : Module.Finite Γ(V, ⊤) Γ(X, ⊤) := g.finite_appTop
  have : Algebra.IsIntegral Γ(V, ⊤) Γ(X, ⊤) := inferInstance
  have key : ∀ γ r, (ρ γ).asHom.appTop.hom (g.appTop.hom r) = g.appTop.hom r := fun γ r => by
    have := congrArg (fun f => f.appTop.hom r) (hρ γ)
    simp only [Scheme.Hom.comp_appTop] at this
    exact this
  have : FaithfulSMul G Γ(X, ⊤) := by
    refine ⟨fun {γ δ} h => ?_⟩
    have h1 : ρ γ⁻¹ = ρ δ⁻¹ := End.ext (ext_of_isAffine (by ext b; exact h b))
    have h2 : (ρ (δ * γ⁻¹)).asHom = 𝟙 X := by
      rw [map_mul, h1, ← map_mul, mul_inv_cancel, map_one, End.one_asHom]
    exact (mul_inv_eq_one.mp (hfaith _ h2)).symm
  have : SMulCommClass G Γ(V, ⊤) Γ(X, ⊤) := by
    refine ⟨fun γ r b => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', RingHom.algebraMap_toAlgebra]
    congr 1
    exact key _ r
  refine isGaloisGroup_of_card_eq_finrank_module G _ _ ?_
  rw [hcard]
  exact finrank_eq_module_finrank g y

variable (hρ : ∀ γ, (ρ γ).asHom ≫ g = g) (hfaith : ∀ γ, (ρ γ).asHom = 𝟙 X → γ = 1) (y : V)
  (hcard : Nat.card G = g.finrank y)
include hρ hfaith hcard

/-- A `G`-invariant morphism `X ⟶ W` to an affine scheme factors through `g`. -/
theorem affine_galois_factor {W : Scheme.{u}} [IsAffine W] (f : X ⟶ W)
    (hf : ∀ γ, (ρ γ).asHom ≫ f = f) : ∃ k : V ⟶ W, g ≫ k = f := by
  have hG := affine_galois_isGaloisGroup g G ρ hρ hfaith y hcard
  letI := sectionsAction G ρ
  letI : Algebra Γ(V, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
  have hcard' : Nat.card G = Module.finrank Γ(V, ⊤) Γ(X, ⊤) :=
    hcard.trans (finrank_eq_module_finrank g y)
  have hinj : Function.Injective (algebraMap Γ(V, ⊤) Γ(X, ⊤)) :=
    algebraMap_injective_of_card_eq_finrank G _ _ hcard'
  have hmem : ∀ w : Γ(W, ⊤), f.appTop.hom w ∈ (algebraMap Γ(V, ⊤) Γ(X, ⊤)).range := by
    intro w
    obtain ⟨r, hr⟩ := hG.isInvariant.isInvariant (f.appTop.hom w) (fun γ => by
      have := congrArg (fun φ => φ.appTop.hom w) (hf γ⁻¹)
      simp only [Scheme.Hom.comp_appTop] at this
      exact this)
    exact ⟨r, hr⟩
  let e : Γ(V, ⊤) ≃+* (algebraMap Γ(V, ⊤) Γ(X, ⊤)).range :=
    RingEquiv.ofBijective (algebraMap Γ(V, ⊤) Γ(X, ⊤)).rangeRestrict
      ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let ψ : Γ(W, ⊤) →+* Γ(V, ⊤) :=
    e.symm.toRingHom.comp (f.appTop.hom.codRestrict _ hmem)
  have hψ : ∀ w, algebraMap Γ(V, ⊤) Γ(X, ⊤) (ψ w) = f.appTop.hom w := by
    intro w
    have := e.apply_symm_apply (f.appTop.hom.codRestrict _ hmem w)
    exact congrArg Subtype.val this
  obtain ⟨k, hk⟩ := exists_hom_appTop_eq (V := V) (CommRingCat.ofHom ψ)
  refine ⟨k, ext_of_isAffine ?_⟩
  rw [Scheme.Hom.comp_appTop, hk]
  ext w
  exact hψ w

/-- `G` acts transitively on the fibres of `g`. -/
theorem affine_galois_transitive (x x' : X) (hx : g x = g x') : ∃ γ, (ρ γ).asHom x = x' := by
  have hG := affine_galois_isGaloisGroup g G ρ hρ hfaith y hcard
  letI := sectionsAction G ρ
  letI : Algebra Γ(V, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
  have nat : ∀ {Z : Scheme.{u}} [IsAffine Z] (h : X ⟶ Z) (x : X),
      Z.isoSpec.hom (h x) = PrimeSpectrum.comap h.appTop.hom (X.isoSpec.hom x) := by
    intro Z _ h x
    have := congrArg (fun φ => φ x) (Scheme.isoSpec_hom_naturality h)
    exact this.symm
  let P : Ideal Γ(X, ⊤) := (X.isoSpec.hom x).asIdeal
  let Q : Ideal Γ(X, ⊤) := (X.isoSpec.hom x').asIdeal
  haveI : P.IsPrime := (X.isoSpec.hom x).isPrime
  haveI : Q.IsPrime := (X.isoSpec.hom x').isPrime
  have hPQ : P.under Γ(V, ⊤) = Q.under Γ(V, ⊤) := by
    have h1 := nat g x
    have h2 := nat g x'
    rw [hx] at h1
    have := congrArg PrimeSpectrum.asIdeal (h1.symm.trans h2)
    exact this
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq Γ(V, ⊤) Γ(X, ⊤) G P Q hPQ
  have hmem : ∀ b, b ∈ Q ↔ (ρ γ).asHom.appTop.hom b ∈ P := by
    intro b
    rw [hγ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    show (ρ γ⁻¹⁻¹).asHom.appTop.hom b ∈ P ↔ _
    rw [inv_inv]
  have hinv : ∀ z, X.isoSpec.inv (X.isoSpec.hom z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply]; simp
  refine ⟨γ, ?_⟩
  have h3 : X.isoSpec.hom ((ρ γ).asHom x) = X.isoSpec.hom x' := by
    rw [nat (ρ γ).asHom x]
    exact PrimeSpectrum.ext (Ideal.ext fun b => (hmem b).symm)
  rw [← hinv ((ρ γ).asHom x), h3, hinv]

end Affine

end KLOS.AV

end
