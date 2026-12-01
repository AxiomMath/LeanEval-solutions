module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRelJacobianK2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueG1

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma G-b (part 2), generic form: `PBGoodG` implies `PoincareCompat` at `K = k`

The definitions `clsPG`, `PBGoodG` and the proof of `poincareCompat_of_pbGood_aux` for a generic
`GSetting` / `RelJacobian` / `ModelAJ` (kept free of `RelJacCover` to stay import-cycle free).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec.G
open KLOS.Neron.Spec (PtsAt EssFT picDegZero VanishesAt Sections essFT_algebraMap_fractionRing)

open KLOS.Descent.Lnt (GSetting)
open Stacks.SheafOfModules

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

section PB

open KLOS.Neron.Spec.G.R2 KLOS.Descent.G KLOS.MordellWeil.Weak.Spreading Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt EssFT picDegZero)

variable {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart (j ≫ cb) Ab}

/-- `b ↦ b^*PB` (the generalised-base analogue of `Poincare.clsP`). -/
def clsPG (𝒥 : Over (Spec (CommRingCat.of Ab))) [GrpObj 𝒥]
    (PB : (prodScheme c π 𝒥 Ab).picardGroup) {S : Type u} [CommRing S]
    (ψ : Ab →+* S) (b : PtsAt 𝒥 ψ) : (relFibre c π ψ).picardGroup :=
  pullbackPicardHom (KLOS.Descent.G.clsMapG (c := c) 𝒥 ψ b) PB

/-- The three properties of a Poincaré bundle `PB` used for `PoincareCompat` (generalised-base
analogue of `Poincare.PBGood`). -/
structure PBGoodG (𝒥 : Over (Spec (CommRingCat.of Ab))) [GrpObj 𝒥] (M : ModelAJ c π 𝒥)
    (PB : (prodScheme c π 𝒥 Ab).picardGroup) : Prop where
  /-- `b ↦ b^*PB` has degree `0` at every field point. -/
  deg : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (b : PtsAt 𝒥 ψ),
    clsPG 𝒥 PB ψ b ∈ picDegZero (relπ c π ψ)
  /-- `aj ∘ cls = id` at essentially finite type field points. -/
  aj_cls : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ) (b : PtsAt 𝒥 ψ),
    M.aj ψ hψ (Multiplicative.ofAdd ⟨clsPG 𝒥 PB ψ b, deg ψ b⟩) = b
  /-- `cls` is injective at every generic field point. -/
  inj : ∀ {L : Type u} [Field L] (ψ : Ab →+* L), Function.Injective ψ →
    Function.Injective (clsPG 𝒥 PB ψ)

section PBNat

open KLOS.Descent.G

variable (𝒥 : Over (Spec (CommRingCat.of Ab))) [GrpObj 𝒥]

theorem clsMapG_fst' {S : Type u} [CommRing S] (ψ : Ab →+* S) (b : PtsAt 𝒥 ψ) :
    KLOS.Descent.G.clsMapG (c := c) (π := π) 𝒥 ψ b ≫ pullback.fst _ _ =
      KLOS.Descent.G.fibreMap' c π (RingHom.id Ab) ψ ψ rfl :=
  pullback.lift_fst _ _ _

theorem clsMapG_snd' {S : Type u} [CommRing S] (ψ : Ab →+* S) (b : PtsAt 𝒥 ψ) :
    KLOS.Descent.G.clsMapG (c := c) (π := π) 𝒥 ψ b ≫ pullback.snd (relπ c π (algebraMap Ab Ab))
        (restrictGrpObj Ab 𝒥).hom =
      relπ c π ψ ≫ ((restrictPts 𝒥 ψ).symm b).left :=
  pullback.lift_snd _ _ _

theorem clsMapG_nat {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Ab →+* S) (θ : S →+* S') (ψ' : Ab →+* S')
    (hθ : θ.comp ψ = ψ') (b : PtsAt 𝒥 ψ) :
    KLOS.Descent.G.fibreMap' c π ψ θ ψ' hθ ≫ KLOS.Descent.G.clsMapG (c := c) 𝒥 ψ b =
      KLOS.Descent.G.clsMapG (c := c) 𝒥 ψ' (PtsAt.map 𝒥 θ hθ b) := by
  have e2 : (restrictPts 𝒥 ψ').symm (PtsAt.map 𝒥 θ hθ b) =
      PtsAt.map (restrictGrpObj Ab 𝒥) θ hθ ((restrictPts 𝒥 ψ).symm b) := by
    apply (restrictPts 𝒥 ψ').injective
    rw [MulEquiv.apply_symm_apply, restrictPts_map 𝒥 θ hθ, MulEquiv.apply_symm_apply]
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ?_).trans (clsMapG_fst' 𝒥 ψ' _).symm
    refine (congrArg (KLOS.Descent.G.fibreMap' c π ψ θ ψ' hθ ≫ ·) (clsMapG_fst' 𝒥 ψ b)).trans ?_
    subst hθ
    apply pullback.hom_ext
    · simp only [Category.assoc, KLOS.Descent.G.fibreMap'_fst]
    · simp only [Category.assoc, KLOS.Descent.G.fibreMap'_snd, fibreMap'_snd_assoc, ← Spec.map_comp]
      rfl
  · refine ((Category.assoc _ _ _).trans ?_).trans (clsMapG_snd' 𝒥 ψ' _).symm
    refine (congrArg (KLOS.Descent.G.fibreMap' c π ψ θ ψ' hθ ≫ ·) (clsMapG_snd' 𝒥 ψ b)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (KLOS.Descent.G.fibreMap'_snd (c := c) (π := π) ψ θ ψ' hθ)).trans ?_
    rw [e2]
    exact Category.assoc _ _ _

theorem clsPG_nat (PB : (prodScheme c π 𝒥 Ab).picardGroup)
    {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Ab →+* S) (θ : S →+* S') (ψ' : Ab →+* S')
    (hθ : θ.comp ψ = ψ') (b : PtsAt 𝒥 ψ) :
    pullbackPicardHom (KLOS.Descent.G.fibreMap' c π ψ θ ψ' hθ) (clsPG 𝒥 PB ψ b) =
      clsPG 𝒥 PB ψ' (PtsAt.map 𝒥 θ hθ b) := by
  refine (pullbackPicardHom_comp_apply _ _ _).symm.trans ?_
  exact congrArg (fun m => pullbackPicardHom m PB) (clsMapG_nat 𝒥 ψ θ ψ' hθ b)

/-- For `K = k`: if `x0 ∈ Pic T` restricts (via `T ×_U Spec(k ⊗ Ab) → T_k ≅ T`) to `y^*PB`, then its
restriction to every fibre `T_ψ'` is `(θ y)^*PB`. -/
theorem restr_eq_clsPG {PB : (prodScheme c π 𝒥 Ab).picardGroup} {y : KLOS.Descent.G.Sec (k := k) Ab 𝒥 k}
    (x0 : T.picardGroup)
    (hx : pullbackPicardHom (KLOS.Descent.G.chartToBase c π k) (KLOS.Descent.G.picEquivK (j ≫ cb) π x0) =
      clsPG 𝒥 PB (KLOS.Descent.G.inclA (k := k) Ab k) y)
    {S : Type u} [CommRing S] (θ : k ⊗[k] Ab →+* S) (ψ' : Ab →+* S)
    (hθ : θ.comp (KLOS.Descent.G.inclA (k := k) Ab k) = ψ') :
    pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom ψ') ≫ c.ι)) x0 =
      clsPG 𝒥 PB ψ' (PtsAt.map 𝒥 θ hθ y) := by
  rw [← clsPG_nat 𝒥 PB (KLOS.Descent.G.inclA (k := k) Ab k) θ ψ' hθ y, ← hx]
  have h1 : KLOS.Descent.G.chartToBase c π k ≫ KLOS.Descent.G.eT0 (j ≫ cb) π = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hm : KLOS.Descent.G.fibreMap' c π (KLOS.Descent.G.inclA (k := k) Ab k) θ ψ' hθ ≫ KLOS.Descent.G.chartToBase c π k ≫ KLOS.Descent.G.eT0 (j ≫ cb) π =
      pullback.fst π (Spec.map (CommRingCat.ofHom ψ') ≫ c.ι) := by
    rw [h1, KLOS.Descent.G.fibreMap'_fst]
  calc pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom ψ') ≫ c.ι)) x0
      = pullbackPicardHom (KLOS.Descent.G.fibreMap' c π (KLOS.Descent.G.inclA (k := k) Ab k) θ ψ' hθ ≫ KLOS.Descent.G.chartToBase c π k ≫
          KLOS.Descent.G.eT0 (j ≫ cb) π) x0 := by rw [hm]
    _ = _ := by
      rw [pullbackPicardHom_comp_apply, pullbackPicardHom_comp_apply]; rfl

end PBNat

end PB

theorem ptsAt_map_eq_self {A B : Type u} [CommRing A] [CommRing B]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {ψ : A →+* B} (e : B →+* B)
    (he : e = RingHom.id B) (h : e.comp ψ = ψ) (w : PtsAt J ψ) : PtsAt.map J e h w = w := by
  subst he; exact PtsAt.map_id J w

theorem ptsAt_map_fractionRing_injective {A S : Type u} [CommRing A] [CommRing S] [IsDomain S]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsAbelianScheme J] {ψ : A →+* S}
    (σ σ' : PtsAt J ψ)
    (hσ : PtsAt.map J (algebraMap S (FractionRing S)) rfl σ =
      PtsAt.map J (algebraMap S (FractionRing S)) rfl σ') : σ = σ' := by
  have h1 := congrArg CategoryTheory.Over.Hom.left hσ
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left,
    KLOS.Neron.Spec.ptsHom, Over.homMk_left] at h1
  haveI : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom ψ)) :
      Over (Spec (CommRingCat.of A))).left :=
    (inferInstance : IsReduced (Spec (CommRingCat.of S)))
  apply Over.OverMorphism.ext
  refine ext_of_isDominant_of_isSeparated J.hom ?_
    (Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S)))) h1
  have e1 := Over.w σ
  have e2 := Over.w σ'
  simp only [Over.mk_hom] at e1 e2
  exact e1.trans e2.symm

section Main

open KLOS.Descent.G

variable {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- **G-b, part 2 (generic form).**  A good rigidified Poincaré bundle makes
`KLOS.Descent.G.relJacobianK_of_relJacobian` satisfy `PoincareCompat`: the Abel–Jacobi map `aj` inverts `cls`
(`PBGoodG.aj_cls`), `KLOS.Descent.G.PhiLink` identifies `R.Φ` with `aj`, and `Pic(T_k) = Pic(T)`. -/
theorem poincareCompat_of_pbGood_aux [IsDomain Ab] (h : GSetting k Cb U T cb j π)
    (c : Chart (j ≫ cb) Ab) (R : KLOS.Neron.Spec.G.RelJacobian h c) (M : ModelAJ c π R.J)
    (hlink : KLOS.Descent.G.PhiLink h c R M) (σ : U ⟶ T) (hσ : σ ≫ π = 𝟙 U)
    (PB : (KLOS.Neron.Spec.G.R2.prodScheme c π R.J Ab).picardGroup)
    (hrig : pullbackPicardHom (KLOS.Descent.G.rigidMap (c := c) σ hσ R.J) PB = 0)
    (hPB : PBGoodG R.J M PB) :
    (KLOS.Descent.G.relJacobianK_of_relJacobian h c R M hlink).PoincareCompat σ hσ := by
  classical
  refine ⟨PB, hrig, ?_, ?_⟩
  · intro y x hx
    refine (KLOS.Descent.G.mem_P0K_iff c x).2 ?_
    rw [KLOS.Descent.G.mem_degZero_iff_rational c]
    have hx' : pullbackPicardHom (KLOS.Descent.G.chartToBase c π k)
        (KLOS.Descent.G.picEquivK (j ≫ cb) π ((KLOS.Descent.G.picEquivK (j ≫ cb) π).symm x)) =
        clsPG R.J PB (KLOS.Descent.G.inclA (k := k) Ab k) y := by
      rw [AddEquiv.apply_symm_apply]; exact hx
    intro φ
    rw [restr_eq_clsPG R.J _ hx' (KLOS.Descent.G.evT Ab k φ).toRingHom φ.toRingHom (KLOS.Descent.G.evT_comp_inclA Ab k φ)]
    exact hPB.deg _ _
  · intro (x : KLOS.Descent.G.P0K c (π := π)) y hx
    set x0 : degZero c π := (KLOS.Descent.G.P0eqK c (π := π)).symm x with hx0def
    have hx0 : KLOS.Descent.G.picEquivK (j ≫ cb) π (x0 : T.picardGroup) = (x : _) := by
      rw [hx0def, KLOS.Descent.G.coe_P0eqK_symm, AddEquiv.apply_symm_apply]
    have hx' : pullbackPicardHom (KLOS.Descent.G.chartToBase c π k) (KLOS.Descent.G.picEquivK (j ≫ cb) π (x0 : T.picardGroup)) =
        clsPG R.J PB (KLOS.Descent.G.inclA (k := k) Ab k) y := by
      rw [hx0]; exact hx
    show KLOS.Descent.G.ΦK h c R (Multiplicative.ofAdd x) = y
    rw [KLOS.Descent.G.ΦK_apply]
    let ρ : k ⊗[k] Ab →+* Ab := (Algebra.TensorProduct.lid k Ab).toRingEquiv.toRingHom
    have hρ : ρ.comp (KLOS.Descent.G.inclA (k := k) Ab k) = RingHom.id Ab := by
      ext z; simp [ρ, KLOS.Descent.G.inclA]
    have hρ' : (KLOS.Descent.G.inclA (k := k) Ab k).comp ρ = RingHom.id (k ⊗[k] Ab) := by
      ext z
      · simp [ρ, KLOS.Descent.G.inclA]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      · simp [ρ, KLOS.Descent.G.inclA]
    have injρ : Function.Injective (PtsAt.map R.J ρ hρ) := by
      intro a b hab
      have := congrArg (PtsAt.map R.J (KLOS.Descent.G.inclA (k := k) Ab k) (RingHom.comp_id _)) hab
      rw [PtsAt.map_map, PtsAt.map_map] at this
      rwa [ptsAt_map_eq_self R.J _ hρ', ptsAt_map_eq_self R.J _ hρ'] at this
    set ψK := algebraMap Ab (FractionRing Ab) with hψK
    have hess := essFT_algebraMap_fractionRing Ab
    have hθ : (ψK.comp ρ).comp (KLOS.Descent.G.inclA (k := k) Ab k) = ψK := by
      rw [RingHom.comp_assoc, hρ, RingHom.comp_id]
    set b : PtsAt R.J ψK := PtsAt.map R.J (ψK.comp ρ) hθ y with hb
    have hxK : pullbackPicardHom (baseFibreι c π ψK) (x0 : T.picardGroup) = clsPG R.J PB ψK b :=
      restr_eq_clsPG R.J _ hx' (ψK.comp ρ) ψK hθ
    have hdegK : pullbackPicardHom (baseFibreι c π ψK) (x0 : T.picardGroup) ∈
        picDegZero (baseFibreπ c π ψK) := by
      rw [hxK]; exact hPB.deg ψK b
    have hlk := hlink ψK hess x0 hdegK
    have hsub : (⟨_, hdegK⟩ : picDegZero (baseFibreπ c π ψK)) =
        ⟨clsPG R.J PB ψK b, hPB.deg ψK b⟩ := Subtype.ext hxK
    rw [hsub, hPB.aj_cls ψK hess b] at hlk
    apply injρ
    apply ptsAt_map_fractionRing_injective R.J
    rw [PtsAt.map_map, PtsAt.map_map, PtsAt.map_ofSection]
    exact hlk

end Main

end KLOS.Descent

end
