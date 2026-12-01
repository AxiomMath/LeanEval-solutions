module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Ext
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Field

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: the Abel–Jacobi map attached to Poincaré data

Over the base `A' = k[X]_{f'}` with Poincaré data `P` (cover `B`, Poincaré bundle `PB`), and `s`, `s'`
as in L3, L4: for a field point `ψt : A' → L` with `ψt(s s' a) ≠ 0` we construct
`ajCore ψt : Pic⁰(T_ψt) →* 𝒥(ψt)` characterised by `cls_γ(κ_* ajCore x) = x_M` for every
"triple" `(M, κ : L → M, γ : B → M)` over `ψt`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

section Core

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  (h : KLOS.Neron.Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)
  (s s' : Localization.Away f')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Localization.Away f' →+* L)
      (hβ : β.comp (algebraMap (Localization.Away f') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) = ψ),
      β (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      β' (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)

variable {L : Type u} [Field L] (ψt : Localization.Away f' →+* L)

theorem ne_zero_of_hom {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    {t : Localization.Away f'} (ht : ψt t ≠ 0) :
    γ (algebraMap (Localization.Away f') P.cov.B t) ≠ 0 := by
  have : γ (algebraMap (Localization.Away f') P.cov.B t) = κ (ψt t) := RingHom.congr_fun hγ t
  rw [this]
  exact fun h0 => ht (κ.injective (by rw [h0, map_zero]))

include H3 in
/-- `GoodAt` for a triple. -/
theorem goodAt_tri (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) : GoodAt c' π 𝒥 P.PB γ :=
  H3 γ (ne_zero_of_hom P ψt γ κ hγ hs) (by rw [hγ]; exact hess)

theorem essFT_algebraMap_of_finite {L L'' : Type u} [Field L] [Field L''] [Algebra L L'']
    [FiniteDimensional L L''] : EssFT (algebraMap L L'') := by
  refine essFT_of_finite _ ?_
  have e : (algebraMap L L'').toAlgebra = ‹Algebra L L''› := Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [e]; infer_instance

/-- Evaluation `𝒥(κ ψt) ≃ Pic⁰(T_{κ ψt})` at a triple. -/
def triE (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) :
    PtsAt 𝒥 (κ.comp ψt) ≃* Multiplicative (picDegZero (baseFibreπ c' π (κ.comp ψt))) :=
  clsEquiv c' π 𝒥 hγ (goodAt_tri P s H3 ψt hs γ κ hγ hess)

/-- The Abel–Jacobi map at a triple, valued in `𝒥(κ ψt)`. -/
def bTri (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) :
    Multiplicative (picDegZero (baseFibreπ c' π ψt)) →* PtsAt 𝒥 (κ.comp ψt) :=
  (triE P s H3 ψt hs γ κ hγ hess).symm.toMonoidHom.comp (picBC h c' κ rfl)

theorem clsFor_bTri (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) (x : Multiplicative (picDegZero (baseFibreπ c' π ψt))) :
    clsFor c' π 𝒥 P.PB γ (κ.comp ψt) hγ (bTri h P s H3 ψt hs γ κ hγ hess x) =
      pullbackPicardHom (baseFibreMap c' π κ rfl) (Multiplicative.toAdd x).1 := by
  have := clsEquiv_val c' π 𝒥 hγ (goodAt_tri P s H3 ψt hs γ κ hγ hess)
    (bTri h P s H3 ψt hs γ κ hγ hess x)
  rw [← this]
  unfold bTri
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  rw [show clsEquiv c' π 𝒥 hγ (goodAt_tri P s H3 ψt hs γ κ hγ hess) = triE P s H3 ψt hs γ κ hγ hess from rfl,
    MulEquiv.apply_symm_apply]
  rfl

/-- Galois data: a finite Galois extension `L''/L` and a point `β : B → L''` over `ψt`. -/
structure GalData (ψt : Localization.Away f' →+* L) where
  L'' : Type u
  [field : Field L'']
  [alg : Algebra L L'']
  [fd : FiniteDimensional L L'']
  [gal : IsGalois L L'']
  β : P.cov.B →+* L''
  hβ : β.comp (algebraMap (Localization.Away f') P.cov.B) = (algebraMap L L'').comp ψt

attribute [instance] GalData.field GalData.alg GalData.fd GalData.gal

theorem exists_galData [CharZero k] (ha : ψt P.cov.a ≠ 0) : Nonempty (GalData P ψt) := by
  haveI : CharZero L := charZero_of_injective_ringHom (f := ψt.comp (algebraMap k (Localization.Away f')))
    (RingHom.injective _)
  have hu : IsUnit (ψt P.cov.a) := isUnit_iff_ne_zero.2 ha
  let ψR : Localization.Away P.cov.a →+* L := IsLocalization.Away.lift P.cov.a hu
  obtain ⟨L'', _, _, _, _, β, hβ⟩ := exists_galois_point (R := Localization.Away P.cov.a)
    (B := P.cov.B) ψR
  refine ⟨⟨L'', β, ?_⟩⟩
  rw [IsScalarTower.algebraMap_eq (Localization.Away f') (Localization.Away P.cov.a) P.cov.B,
    ← RingHom.comp_assoc, hβ, RingHom.comp_assoc]
  congr 1
  exact IsLocalization.Away.lift_comp P.cov.a hu

include H3 H4 in
/-- **Galois invariance of the Abel–Jacobi point of the Galois triple** (uses L4). -/
theorem bTri_galois_fixed (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0)
    (hess : EssFT ψt) (x : Multiplicative (picDegZero (baseFibreπ c' π ψt)))
    (σ : gd.L'' ≃ₐ[L] gd.L'') :
    PtsAt.map 𝒥 (σ : gd.L'' →+* gd.L'') (galois_comp_eq ψt σ)
      (bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x) =
      bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x := by
  set ι : L →+* gd.L'' := algebraMap L gd.L'' with hι
  have hess' : EssFT (ι.comp ψt) := essFT_comp ψt _ hess essFT_algebraMap_of_finite
  set β' : P.cov.B →+* gd.L'' := (σ : gd.L'' →+* gd.L'').comp gd.β with hβ'def
  have hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) = ι.comp ψt := by
    rw [hβ'def, RingHom.comp_assoc, gd.hβ]; exact galois_comp_eq ψt σ
  set b := bTri h P s H3 ψt hs gd.β ι gd.hβ hess' x with hb
  have hg' := goodAt_tri P s H3 ψt hs β' ι hβ' hess'
  apply (goodAtFor c' π 𝒥 hβ' hg').2.2.1
  have e1 := clsFor_map c' π 𝒥 P.PB gd.β β' (σ : gd.L'' →+* gd.L'') rfl gd.hβ hβ'
    (galois_comp_eq ψt σ) b
  rw [e1, clsFor_bTri h P s H3 ψt hs gd.β ι gd.hβ hess' x]
  rw [← pullbackPicardHom_comp_apply]
  have e2 : baseFibreMap c' π (σ : gd.L'' →+* gd.L'') (galois_comp_eq ψt σ) ≫
      baseFibreMap c' π ι rfl = baseFibreMap c' π ι rfl := by
    rw [baseFibreMap_comp c' π ι (σ : gd.L'' →+* gd.L'') rfl (galois_comp_eq ψt σ)]
    exact baseFibreMap_congr c' π (by ext a; exact σ.commutes a) _ _
  rw [e2]
  have e3 := H4 gd.β β' (ι.comp ψt) gd.hβ hβ'
    (ne_zero_of_hom P ψt gd.β ι gd.hβ hs') (ne_zero_of_hom P ψt β' ι hβ' hs') b
  rw [← e3, hb, clsFor_bTri h P s H3 ψt hs gd.β ι gd.hβ hess' x]

/-- `𝒥(ψt) → 𝒥(ι ψt)` along the Galois extension `ι : L → L''`. -/
abbrev ptsIota (gd : GalData P ψt) : PtsAt 𝒥 ψt →* PtsAt 𝒥 ((algebraMap L gd.L'').comp ψt) :=
  PtsAt.map 𝒥 (algebraMap L gd.L'') rfl

include H3 H4 in
theorem bTri_mem_range (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0)
    (hess : EssFT ψt) (x : Multiplicative (picDegZero (baseFibreπ c' π ψt))) :
    bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x ∈ (ptsIota P ψt gd).range := by
  obtain ⟨b0, hb0⟩ := exists_pts_of_galois_fixed 𝒥 ψt
    (bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x)
    (bTri_galois_fixed h P s s' H3 H4 ψt gd hs hs' hess x)
  exact ⟨b0, hb0⟩

include H3 H4 in
/-- **The Abel–Jacobi map** `Pic⁰(T_ψt) → 𝒥(ψt)`: Galois descent of `cls_β⁻¹`. -/
def ajCore (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0) (hess : EssFT ψt) :
    Multiplicative (picDegZero (baseFibreπ c' π ψt)) →* PtsAt 𝒥 ψt :=
  (MonoidHom.ofInjective (ptsMap_injective 𝒥 (algebraMap L gd.L'') rfl)).symm.toMonoidHom.comp
    ((bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite)).codRestrict (ptsIota P ψt gd).range
      (bTri_mem_range h P s s' H3 H4 ψt gd hs hs' hess))

include H3 H4 in
theorem ptsIota_ajCore (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0) (hess : EssFT ψt)
    (x : Multiplicative (picDegZero (baseFibreπ c' π ψt))) :
    ptsIota P ψt gd (ajCore h P s s' H3 H4 ψt gd hs hs' hess x) =
      bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x := by
  have := (MonoidHom.ofInjective (ptsMap_injective 𝒥 (algebraMap L gd.L'') rfl)).apply_symm_apply
    ⟨bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
        (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x, bTri_mem_range h P s s' H3 H4 ψt gd hs hs' hess x⟩
  exact congrArg Subtype.val this

theorem triE_bTri (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) (x : Multiplicative (picDegZero (baseFibreπ c' π ψt))) :
    triE P s H3 ψt hs γ κ hγ hess (bTri h P s H3 ψt hs γ κ hγ hess x) = picBC h c' κ rfl x := by
  unfold bTri
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply]

theorem bTri_injective (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) (hκ : EssFT κ) :
    Function.Injective (bTri h P s H3 ψt hs γ κ hγ hess) := by
  intro x x' hxx
  apply picBC_injective h c' κ rfl hκ
  rw [← triE_bTri h P s H3 ψt hs γ κ hγ hess, ← triE_bTri h P s H3 ψt hs γ κ hγ hess x', hxx]

include H3 H4 in
theorem ajCore_injective (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0) (hess : EssFT ψt) :
    Function.Injective (ajCore h P s s' H3 H4 ψt gd hs hs' hess) := by
  intro x x' hxx
  apply bTri_injective h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
    (essFT_comp ψt _ hess essFT_algebraMap_of_finite)
    essFT_algebraMap_of_finite
  rw [← ptsIota_ajCore h P s s' H3 H4 ψt gd hs hs' hess, ← ptsIota_ajCore h P s s' H3 H4 ψt gd hs hs' hess x', hxx]

include H3 H4 in
theorem cls_ptsIota_invariant (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0)
    (hess : EssFT ψt) (b0 : PtsAt 𝒥 ψt) (σ : gd.L'' ≃ₐ[L] gd.L'') :
    pullbackPicardHom (baseFibreMap c' π (σ : gd.L'' →+* gd.L'') (galois_comp_eq ψt σ))
      (clsFor c' π 𝒥 P.PB gd.β _ gd.hβ (ptsIota P ψt gd b0)) =
    clsFor c' π 𝒥 P.PB gd.β _ gd.hβ (ptsIota P ψt gd b0) := by
  obtain ⟨b, hb⟩ : ∃ b, b = ptsIota P ψt gd b0 := ⟨_, rfl⟩
  rw [← hb]
  obtain ⟨β', hβ'def⟩ : ∃ β' : P.cov.B →+* gd.L'', β' = (σ : gd.L'' →+* gd.L'').comp gd.β :=
    ⟨_, rfl⟩
  have hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) =
      (algebraMap L gd.L'').comp ψt := by
    rw [hβ'def, RingHom.comp_assoc, gd.hβ]; exact galois_comp_eq ψt σ
  have e1 := clsFor_map c' π 𝒥 P.PB gd.β β' (σ : gd.L'' →+* gd.L'') hβ'def.symm gd.hβ hβ'
    (galois_comp_eq ψt σ) b
  have hfix : PtsAt.map 𝒥 (σ : gd.L'' →+* gd.L'') (galois_comp_eq ψt σ) b = b := by
    rw [hb, show ptsIota P ψt gd b0 = PtsAt.map 𝒥 (algebraMap L gd.L'') rfl b0 from rfl,
      PtsAt.map_map]
    exact PtsAt.map_congr 𝒥 (by ext a; exact σ.commutes a) _ _ b0
  have e3 := H4 gd.β β' ((algebraMap L gd.L'').comp ψt) gd.hβ hβ'
    (ne_zero_of_hom P ψt gd.β _ gd.hβ hs') (ne_zero_of_hom P ψt β' _ hβ' hs') b
  rw [hfix] at e1
  rw [← e1, ← e3]

include H3 H4 in
theorem ajCore_surjective (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0) (hess : EssFT ψt)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c' π ψt, σ ≫ baseFibreπ c' π ψt = 𝟙 _) :
    Function.Surjective (ajCore h P s s' H3 H4 ψt gd hs hs' hess) := by
  intro b0
  have hess' : EssFT ((algebraMap L gd.L'').comp ψt) :=
    essFT_comp ψt _ hess essFT_algebraMap_of_finite
  obtain ⟨b, hb⟩ : ∃ b, b = ptsIota P ψt gd b0 := ⟨_, rfl⟩
  have hg := goodAt_tri P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ hess'
  obtain ⟨y, hy⟩ : ∃ y, y = clsEquiv c' π 𝒥 gd.hβ hg b := ⟨_, rfl⟩
  have hinv : ∀ σ : gd.L'' ≃ₐ[L] gd.L'',
      pullbackPicardHom (baseFibreMap c' π (σ : gd.L'' →+* gd.L'') (galois_comp_eq ψt σ))
        (Multiplicative.toAdd y).1 = (Multiplicative.toAdd y).1 := by
    intro σ
    rw [hy, clsEquiv_val]
    rw [hb]
    exact cls_ptsIota_invariant P s s' H3 H4 ψt gd hs hs' hess b0 σ
  obtain ⟨x, hx, hxy⟩ := pic0_galois_descent h c' ψt hpt _ (Multiplicative.toAdd y).2 hinv
  refine ⟨Multiplicative.ofAdd ⟨x, hx⟩, ?_⟩
  apply ptsMap_injective 𝒥 (algebraMap L gd.L'') rfl
  show ptsIota P ψt gd _ = ptsIota P ψt gd b0
  rw [ptsIota_ajCore h P s s' H3 H4 ψt gd hs hs' hess, ← hb]
  have h1 : picBC h c' (algebraMap L gd.L'') rfl (Multiplicative.ofAdd ⟨x, hx⟩) = y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact hxy
  have h2 := triE_bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ hess'
    (Multiplicative.ofAdd ⟨x, hx⟩)
  rw [h1] at h2
  have h3 : triE P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ hess' b = y := by
    rw [hy]; rfl
  apply (triE P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ hess').injective
  rw [h2, h3]

include H4 in
/-- Comparison of two triples over a common field extension, via L4. -/
theorem cls_compare (gd : GalData P ψt) (hs' : ψt s' ≠ 0) {M L3 : Type u} [Field M] [Field L3]
    (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (ψ3 : Localization.Away f' →+* L3) (a : M →+* L3) (b : gd.L'' →+* L3)
    (ha : a.comp (κ.comp ψt) = ψ3) (hb : b.comp ((algebraMap L gd.L'').comp ψt) = ψ3)
    (hab : a.comp κ = b.comp (algebraMap L gd.L'')) (w : PtsAt 𝒥 ψt) :
    pullbackPicardHom (baseFibreMap c' π a ha)
      (clsFor c' π 𝒥 P.PB γ (κ.comp ψt) hγ (PtsAt.map 𝒥 κ rfl w)) =
    pullbackPicardHom (baseFibreMap c' π b hb)
      (clsFor c' π 𝒥 P.PB gd.β ((algebraMap L gd.L'').comp ψt) gd.hβ (ptsIota P ψt gd w)) := by
  have hγ3' : (a.comp γ).comp (algebraMap (Localization.Away f') P.cov.B) =
      (a.comp κ).comp ψt := by
    rw [RingHom.comp_assoc, hγ, RingHom.comp_assoc]
  have hβ3' : (b.comp gd.β).comp (algebraMap (Localization.Away f') P.cov.B) =
      (b.comp (algebraMap L gd.L'')).comp ψt := by
    rw [RingHom.comp_assoc, gd.hβ, RingHom.comp_assoc]
  have hγ3 : (a.comp γ).comp (algebraMap (Localization.Away f') P.cov.B) = ψ3 := by
    rw [hγ3', RingHom.comp_assoc, ha]
  have hβ3 : (b.comp gd.β).comp (algebraMap (Localization.Away f') P.cov.B) = ψ3 := by
    rw [hβ3', RingHom.comp_assoc, hb]
  have e1 := clsFor_map c' π 𝒥 P.PB γ (a.comp γ) a rfl hγ hγ3 ha (PtsAt.map 𝒥 κ rfl w)
  have e2 := clsFor_map c' π 𝒥 P.PB gd.β (b.comp gd.β) b rfl gd.hβ hβ3 hb (ptsIota P ψt gd w)
  have hpts : PtsAt.map 𝒥 a ha (PtsAt.map 𝒥 κ rfl w) = PtsAt.map 𝒥 b hb (ptsIota P ψt gd w) := by
    show _ = PtsAt.map 𝒥 b hb (PtsAt.map 𝒥 (algebraMap L gd.L'') rfl w)
    rw [PtsAt.map_map, PtsAt.map_map]
    exact PtsAt.map_congr 𝒥 hab _ _ w
  rw [← e1, ← e2, hpts]
  exact H4 (a.comp γ) (b.comp gd.β) ψ3 hγ3 hβ3 (ne_zero_of_hom P ψt (a.comp γ) (a.comp κ) hγ3' hs')
    (ne_zero_of_hom P ψt (b.comp gd.β) (b.comp (algebraMap L gd.L'')) hβ3' hs') _

theorem triE_val (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) (w : PtsAt 𝒥 (κ.comp ψt)) :
    (Multiplicative.toAdd (triE P s H3 ψt hs γ κ hγ hess w)).1 =
      clsFor c' π 𝒥 P.PB γ (κ.comp ψt) hγ w :=
  clsEquiv_val c' π 𝒥 hγ (goodAt_tri P s H3 ψt hs γ κ hγ hess) w

theorem picBC_triE_val (hs : ψt s ≠ 0) {M L3 : Type u} [Field M] [Field L3]
    (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) {ψ3 : Localization.Away f' →+* L3} (a : M →+* L3)
    (ha : a.comp (κ.comp ψt) = ψ3) (w : PtsAt 𝒥 (κ.comp ψt)) :
    (Multiplicative.toAdd (picBC h c' a ha (triE P s H3 ψt hs γ κ hγ hess w))).1 =
      pullbackPicardHom (baseFibreMap c' π a ha) (clsFor c' π 𝒥 P.PB γ (κ.comp ψt) hγ w) := by
  rw [picBC_val, triE_val]

theorem picBC_picBC_val {M L3 : Type u} [Field M] [Field L3] (κ : L →+* M) (a : M →+* L3)
    {ψ3 : Localization.Away f' →+* L3} (ha : a.comp (κ.comp ψt) = ψ3)
    (x : Multiplicative (picDegZero (baseFibreπ c' π ψt))) :
    (Multiplicative.toAdd (picBC h c' a ha (picBC h c' κ rfl x))).1 =
      pullbackPicardHom (baseFibreMap c' π a ha)
        (pullbackPicardHom (baseFibreMap c' π κ rfl) (Multiplicative.toAdd x).1) := by
  rw [picBC_val, picBC_val]

theorem eq_bTri_of_clsFor (hs : ψt s ≠ 0) {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hess : EssFT (κ.comp ψt)) (x : Multiplicative (picDegZero (baseFibreπ c' π ψt)))
    (b : PtsAt 𝒥 (κ.comp ψt))
    (hb : clsFor c' π 𝒥 P.PB γ (κ.comp ψt) hγ b =
      pullbackPicardHom (baseFibreMap c' π κ rfl) (Multiplicative.toAdd x).1) :
    b = bTri h P s H3 ψt hs γ κ hγ hess x := by
  apply (triE P s H3 ψt hs γ κ hγ hess).injective
  rw [triE_bTri h P s H3 ψt hs γ κ hγ hess x]
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [triE_val P s H3 ψt hs γ κ hγ hess b, picBC_val h c' κ rfl x]
  exact hb

include H3 H4 in
/-- **Characterisation of the Abel–Jacobi map**: for every triple `(M, κ, γ)` over `ψt`,
`κ_*(ajCore x) = cls_γ⁻¹(x_M)`. -/
theorem ajCore_char (gd : GalData P ψt) (hs : ψt s ≠ 0) (hs' : ψt s' ≠ 0) (hess : EssFT ψt)
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (κ : L →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hessM : EssFT (κ.comp ψt)) (x : Multiplicative (picDegZero (baseFibreπ c' π ψt))) :
    PtsAt.map 𝒥 κ rfl (ajCore h P s s' H3 H4 ψt gd hs hs' hess x) =
      bTri h P s H3 ψt hs γ κ hγ hessM x := by
  letI : Algebra L M := κ.toAlgebra
  obtain ⟨L3, _, a, b, hab', hfin⟩ := exists_compositum (L := L) (M := M) (N := gd.L'')
  have hab : a.comp κ = b.comp (algebraMap L gd.L'') := hab'
  have hessa : EssFT a := essFT_of_finite a hfin
  have hb : b.comp ((algebraMap L gd.L'').comp ψt) = a.comp (κ.comp ψt) := by
    rw [← RingHom.comp_assoc, ← hab, RingHom.comp_assoc]
  have hess3 : EssFT (a.comp (κ.comp ψt)) := essFT_comp _ a hessM hessa
  apply (triE P s H3 ψt hs γ κ hγ hessM).injective
  rw [show (triE P s H3 ψt hs γ κ hγ hessM) (bTri h P s H3 ψt hs γ κ hγ hessM x) =
    picBC h c' κ rfl x from triE_bTri h P s H3 ψt hs γ κ hγ hessM x]
  apply picBC_injective h c' a rfl hessa
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  refine (picBC_triE_val h P s H3 ψt hs γ κ hγ hessM a rfl _).trans (Eq.trans ?_
    (picBC_picBC_val h ψt κ a rfl x).symm)
  rw [cls_compare P s' H4 ψt gd hs' γ κ hγ (a.comp (κ.comp ψt)) a b rfl hb hab
    (ajCore h P s s' H3 H4 ψt gd hs hs' hess x)]
  rw [ptsIota_ajCore h P s s' H3 H4 ψt gd hs hs' hess x]
  rw [clsFor_bTri h P s H3 ψt hs gd.β (algebraMap L gd.L'') gd.hβ
      (essFT_comp ψt _ hess essFT_algebraMap_of_finite) x]
  exact pullback_pullback_eq c' π (algebraMap L gd.L'') rfl b hb κ rfl a rfl hab.symm _

end Core

end KLOS.Neron.Spec.R2.L6

end
