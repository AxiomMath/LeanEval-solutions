module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDRing
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: trace data `(k₁, B, τ)` of an abelian scheme over `A = k[X]_f`

`τ : B ×_{k₁} Spec (k₁ ⊗ A) → J` in functor-of-points form: for every commutative ring `R` with
ring maps `θ : k₁ → R`, `ψ : A → R` agreeing on `k`, a group homomorphism
`τ θ ψ : B(R) → J(R over ψ)`, natural in `R`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- The trace datum of an abelian scheme `J` over `A = k[X]_f`: a finite extension `k₁/k`, an
abelian variety `B/k₁` and a homomorphism `τsch : 𝒜 ⟶ 𝒥` of group schemes over `U₁ = Spec k₁[X]_f`,
where `𝒜 = B ×_{k₁} U₁` and `𝒥 = J_{k₁}` are specified by their functors of points
(`eA`, `eJ`: natural group isomorphisms; any two such objects are canonically isomorphic).
`𝒜` is proper and `𝒥` separated over `U₁`. -/
structure TraceData (f : k[X]) (J : Over (Spec (CommRingCat.of (Localization.Away f))))
    [GrpObj J] where
  k₁ : Type u
  [fld : Field k₁]
  [alg : Algebra k k₁]
  fin : Module.Finite k k₁
  B : Over (Spec (CommRingCat.of k₁))
  [grp : GrpObj B]
  [abelian : IsAbelianScheme B]
  𝒜 : Over (Spec (CommRingCat.of (A1 f k₁)))
  [grpA : GrpObj 𝒜]
  [properA : IsProper 𝒜.hom]
  𝒥 : Over (Spec (CommRingCat.of (A1 f k₁)))
  [grpJ : GrpObj 𝒥]
  [sepJ : IsSeparated 𝒥.hom]
  [lfpJ : LocallyOfFinitePresentation 𝒥.hom]
  [qcJ : QuasiCompact 𝒥.hom]
  eA : ∀ {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ₁ : A1 f k₁ →+* R),
    ψ₁.comp (ιk f k₁) = θ → (PtsAt 𝒜 ψ₁ ≃* PtsAt B θ)
  eJ : ∀ {R : Type u} [CommRing R] (ψ₁ : A1 f k₁ →+* R) (ψ : Localization.Away f →+* R),
    ψ₁.comp (ιA f k₁) = ψ → (PtsAt 𝒥 ψ₁ ≃* PtsAt J ψ)
  eA_nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : k₁ →+* R) (ψ₁ : A1 f k₁ →+* R)
    (h : ψ₁.comp (ιk f k₁) = θ) (ρ : R →+* R') (θ' : k₁ →+* R') (ψ₁' : A1 f k₁ →+* R')
    (hθ : ρ.comp θ = θ') (hψ : ρ.comp ψ₁ = ψ₁') (h' : ψ₁'.comp (ιk f k₁) = θ')
    (x : PtsAt 𝒜 ψ₁), eA θ' ψ₁' h' (PtsAt.map 𝒜 ρ hψ x) = PtsAt.map B ρ hθ (eA θ ψ₁ h x)
  eJ_nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (ψ₁ : A1 f k₁ →+* R)
    (ψ : Localization.Away f →+* R) (h : ψ₁.comp (ιA f k₁) = ψ) (ρ : R →+* R')
    (ψ₁' : A1 f k₁ →+* R') (ψ' : Localization.Away f →+* R')
    (hψ₁ : ρ.comp ψ₁ = ψ₁') (hψ : ρ.comp ψ = ψ') (h' : ψ₁'.comp (ιA f k₁) = ψ')
    (x : PtsAt 𝒥 ψ₁), eJ ψ₁' ψ' h' (PtsAt.map 𝒥 ρ hψ₁ x) = PtsAt.map J ρ hψ (eJ ψ₁ ψ h x)
  τsch : 𝒜 ⟶ 𝒥
  [mon : IsMonHom τsch]

attribute [instance] TraceData.fld TraceData.alg TraceData.fin TraceData.grp TraceData.abelian
  TraceData.grpA TraceData.properA TraceData.grpJ TraceData.sepJ TraceData.lfpJ TraceData.qcJ
  TraceData.mon

namespace TraceData

variable {f : k[X]} {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]
  (Tr : TraceData f J)

/-- The functor-of-points transformation `τ θ ψ : B(R) → J(R over ψ)` derived from `τsch`. -/
def τ {R : Type u} [CommRing R] (θ : Tr.k₁ →+* R) (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k Tr.k₁) = ψ.comp (algebraMap k (Localization.Away f))) :
    PtsAt Tr.B θ →* PtsAt J ψ :=
  (Tr.eJ (lift1 f Tr.k₁ θ ψ h) ψ (lift1_comp_ιA f Tr.k₁ θ ψ h)).toMonoidHom.comp
    ((IsMonHom.monoidHom Tr.τsch _).comp
      (Tr.eA θ (lift1 f Tr.k₁ θ ψ h) (lift1_comp_ιk f Tr.k₁ θ ψ h)).symm.toMonoidHom)

theorem nat {R R' : Type u} [CommRing R] [CommRing R'] (θ : Tr.k₁ →+* R)
    (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k Tr.k₁) = ψ.comp (algebraMap k (Localization.Away f)))
    (ρ : R →+* R') (θ' : Tr.k₁ →+* R') (ψ' : Localization.Away f →+* R')
    (hθ : ρ.comp θ = θ') (hψ : ρ.comp ψ = ψ')
    (h' : θ'.comp (algebraMap k Tr.k₁) = ψ'.comp (algebraMap k (Localization.Away f)))
    (x : PtsAt Tr.B θ) :
    Tr.τ θ' ψ' h' (PtsAt.map Tr.B ρ hθ x) = PtsAt.map J ρ hψ (Tr.τ θ ψ h x) := by
  have hρ : ρ.comp (lift1 f Tr.k₁ θ ψ h) = lift1 f Tr.k₁ θ' ψ' h' := by
    apply A1_ringHom_ext
    · rw [RingHom.comp_assoc, lift1_comp_ιk, lift1_comp_ιk, hθ]
    · rw [RingHom.comp_assoc, lift1_comp_ιA, lift1_comp_ιA, hψ]
  have h1 : (Tr.eA θ' (lift1 f Tr.k₁ θ' ψ' h') (lift1_comp_ιk f Tr.k₁ θ' ψ' h')).symm
      (PtsAt.map Tr.B ρ hθ x) =
      PtsAt.map Tr.𝒜 ρ hρ ((Tr.eA θ (lift1 f Tr.k₁ θ ψ h) (lift1_comp_ιk f Tr.k₁ θ ψ h)).symm x) := by
    apply (Tr.eA θ' (lift1 f Tr.k₁ θ' ψ' h') (lift1_comp_ιk f Tr.k₁ θ' ψ' h')).injective
    rw [MulEquiv.apply_symm_apply, Tr.eA_nat θ _ (lift1_comp_ιk f Tr.k₁ θ ψ h) ρ θ' _ hθ hρ,
      MulEquiv.apply_symm_apply]
  have h2 : ∀ y : PtsAt Tr.𝒜 (lift1 f Tr.k₁ θ ψ h),
      PtsAt.map Tr.𝒜 ρ hρ y ≫ Tr.τsch = PtsAt.map Tr.𝒥 ρ hρ (y ≫ Tr.τsch) := by
    intro y
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk]
    exact Category.assoc _ _ _
  simp only [τ, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [h1]
  change Tr.eJ _ _ _ (PtsAt.map Tr.𝒜 ρ hρ _ ≫ Tr.τsch) = _
  rw [h2]
  exact Tr.eJ_nat _ _ (lift1_comp_ιA f Tr.k₁ θ ψ h) ρ _ ψ' hρ hψ _ _

theorem compat_L (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
    (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) :
    ((algebraMap L (L ⊗[k] Localization.Away f)).comp θ).comp (algebraMap k Tr.k₁) =
      (inclA f L).comp (algebraMap k (Localization.Away f)) := by
  rw [RingHom.comp_assoc, hθ]
  ext x
  simp [inclA, Algebra.TensorProduct.algebraMap_apply]

/-- The constant sections: `B(L) → J(L ⊗ A)`. -/
def τSec (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
    (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) : PtsAt Tr.B θ →* Sec f J L :=
  (Tr.τ ((algebraMap L (L ⊗[k] Localization.Away f)).comp θ) (inclA f L) (Tr.compat_L L θ hθ)).comp
    (PtsAt.map Tr.B (algebraMap L (L ⊗[k] Localization.Away f)) rfl)

theorem compat_pt (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
    (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (a : L)
    (h : IsUnit (Polynomial.aeval a f)) :
    θ.comp (algebraMap k Tr.k₁) =
      (evalAwayR f a h).toRingHom.comp (algebraMap k (Localization.Away f)) := by
  rw [hθ]; ext x; simp

/-- `ρ_a = σ_a ∘ τ`: specialization of constant sections is `τ` at the point `a`. -/
theorem Sp_τSec (L : Type u) [Field L] [Algebra k L] (θ : Tr.k₁ →+* L)
    (hθ : θ.comp (algebraMap k Tr.k₁) = algebraMap k L) (a : L)
    (h : IsUnit (Polynomial.aeval a f)) (x : PtsAt Tr.B θ) :
    Sp f J L a h (Tr.τSec L θ hθ x) =
      Tr.τ θ (evalAwayR f a h).toRingHom (Tr.compat_pt L θ hθ a h) x := by
  have e1 : (evT f L a h).toRingHom.comp (algebraMap L (L ⊗[k] Localization.Away f)) =
      RingHom.id L := by
    ext x; simp
  have e2 : (evT f L a h).toRingHom.comp ((algebraMap L (L ⊗[k] Localization.Away f)).comp θ) = θ := by
    rw [← RingHom.comp_assoc, e1, RingHom.id_comp]
  have key := Tr.nat ((algebraMap L (L ⊗[k] Localization.Away f)).comp θ) (inclA f L)
    (Tr.compat_L L θ hθ) (evT f L a h).toRingHom θ (evalAwayR f a h).toRingHom e2
    (evT_comp_inclA f L a h) (Tr.compat_pt L θ hθ a h)
    (PtsAt.map Tr.B (algebraMap L (L ⊗[k] Localization.Away f)) rfl x)
  have e3 : PtsAt.map Tr.B (evT f L a h).toRingHom e2
      (PtsAt.map Tr.B (algebraMap L (L ⊗[k] Localization.Away f)) rfl x) = x := by
    rw [PtsAt.map_map]
    rw [PtsAt.map_congr Tr.B e1 _ (RingHom.id_comp θ) x]
    exact PtsAt.map_id Tr.B x
  rw [e3] at key
  simp only [Sp, τSec, MonoidHom.comp_apply]
  exact key.symm

/-- Naturality of the constant sections in the field of rationality: the rational points of `B`
over `k₁` map into the `k₁`-sections, compatibly with `ι : k₁ → Ω`. -/
theorem τSec_natural (Ω : Type u) [Field Ω] [Algebra k Ω] (ι : Tr.k₁ →ₐ[k] Ω) (y : PtsAt Tr.B (RingHom.id Tr.k₁)) :
    Tr.τSec Ω ι.toRingHom ι.comp_algebraMap (PtsAt.map Tr.B ι.toRingHom (RingHom.comp_id _) y) =
      SecMap f J ι (Tr.τSec Tr.k₁ (RingHom.id Tr.k₁) (RingHom.id_comp _) y) := by
  have e1 : (mapT f ι).toRingHom.comp (algebraMap Tr.k₁ (Tr.k₁ ⊗[k] Localization.Away f)) =
      (algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp ι.toRingHom := by
    ext x; simp [mapT]
  have e2 : (mapT f ι).toRingHom.comp ((algebraMap Tr.k₁ (Tr.k₁ ⊗[k] Localization.Away f)).comp
      (RingHom.id Tr.k₁)) = (algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp ι.toRingHom := by
    rw [RingHom.comp_id]; exact e1
  have key := Tr.nat ((algebraMap Tr.k₁ (Tr.k₁ ⊗[k] Localization.Away f)).comp (RingHom.id Tr.k₁))
    (inclA f Tr.k₁) (Tr.compat_L Tr.k₁ (RingHom.id _) (RingHom.id_comp _))
    (mapT f ι).toRingHom ((algebraMap Ω (Ω ⊗[k] Localization.Away f)).comp ι.toRingHom) (inclA f Ω)
    e2 (mapT_comp_inclA f ι) (by
      have := Tr.compat_L Ω ι.toRingHom ι.comp_algebraMap
      exact this)
    (PtsAt.map Tr.B (algebraMap Tr.k₁ (Tr.k₁ ⊗[k] Localization.Away f)) rfl y)
  simp only [τSec, SecMap, MonoidHom.comp_apply]
  rw [PtsAt.map_map] at key ⊢
  rw [← key]
  congr 1

end TraceData

end KLOS.Descent

end
