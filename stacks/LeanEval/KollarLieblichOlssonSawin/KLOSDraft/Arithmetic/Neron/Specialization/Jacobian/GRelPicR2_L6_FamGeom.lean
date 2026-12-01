module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Sec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2Cls
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJModel

set_option maxSynthPendingDepth 3

/-!
# L6 (family): sections of the Poincaré family over an arbitrary ring `R`

For ring maps `φB : B → R`, `φS : S → R` with `φS ∘ ψS = φB ∘ (A' → B)` and `σ ∈ 𝒥(ψS)`,
`NFam = (sec_σ)^*PB - (T_R → T_S)^*x ∈ Pic(T_R)`, and its restriction to a field point of `R`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg restrictPts')

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
  {B : Type u} [CommRing B] [Algebra (Ab) B]
  {R : Type u} [CommRing R] (φ : B →+* R) (ψR : Ab →+* R)
  (hφ : ψR = φ.comp (algebraMap (Ab) B))

/-- `T_R ⟶ T_B`. -/
def relMapG :
    relFibre c π ψR ⟶ relFibre c π (algebraMap (Ab) B) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ)) (by
      subst hφ
      rw [pullback.condition, Category.assoc]
      congr 1
      symm
      rw [← Category.assoc, ← Spec.map_comp]
      rfl)

/-- The section map `T_R ⟶ T_B ×_B 𝒥_B` attached to `b ∈ 𝒥(ψR)`. -/
def secMapG (b : PtsAt 𝒥 ψR) : relFibre c π ψR ⟶ prodScheme c π 𝒥 B :=
  pullback.lift (relMapG c π φ ψR hφ)
    (pullback.snd _ _ ≫ ((restrictPts' 𝒥 φ ψR hφ.symm).symm b).left) (by
      have hb := Over.w ((restrictPts' 𝒥 φ ψR hφ.symm).symm b)
      simp only [Over.mk_hom] at hb
      rw [Category.assoc, hb]
      exact pullback.lift_snd _ _ _)

theorem restrictPts_symm_map_aux {M : Type u} [Field M] (ρ : R →+* M)
    (b : PtsAt 𝒥 (φ.comp (algebraMap (Ab) B))) :
    (restrictPts 𝒥 (ρ.comp φ)).symm
        (PtsAt.map 𝒥 ρ (ψ := φ.comp (algebraMap (Ab) B))
          (ψ' := (ρ.comp φ).comp (algebraMap (Ab) B)) (RingHom.comp_assoc (algebraMap (Ab) B) φ ρ).symm b) =
      PtsAt.map (restrictGrpObj B 𝒥) ρ (ψ := φ) (ψ' := ρ.comp φ) rfl
        ((restrictPts' 𝒥 φ _ rfl).symm b) := by
  apply (restrictPts 𝒥 (ρ.comp φ)).injective
  rw [MulEquiv.apply_symm_apply,
    KLOS.MordellWeil.Weak.Spreading.restrictPts_map 𝒥 ρ rfl]
  congr 1
  exact (MulEquiv.apply_symm_apply (restrictPts 𝒥 φ) b).symm

theorem clsAux_comp_secMapG {M : Type u} [Field M] (ρ : R →+* M) (b : PtsAt 𝒥 ψR) :
    (letI : Algebra (Ab) R := ψR.toAlgebra; clsAux c π ρ) ≫
        secMapG c π 𝒥 φ ψR hφ b =
      L2.clsMapFor c π 𝒥 (ρ.comp φ) (ρ.comp ψR) (by rw [hφ]; rfl) (PtsAt.map 𝒥 ρ rfl b) := by
  subst hφ
  letI : Algebra (Ab) R := (φ.comp (algebraMap (Ab) B)).toAlgebra
  change clsAux c π ρ ≫ _ = clsMap c π 𝒥 (ρ.comp φ) (PtsAt.map 𝒥 ρ rfl b)
  apply pullback.hom_ext
  · rw [Category.assoc]
    have h1 : secMapG c π 𝒥 φ _ rfl b ≫ pullback.fst _ _ = relMapG c π φ _ rfl :=
      pullback.lift_fst _ _ _
    rw [h1]
    unfold clsMap
    rw [pullback.lift_fst]
    apply pullback.hom_ext
    · have h2 : relMapG c π φ _ rfl ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
      rw [Category.assoc, h2]
      have h3 : clsAux c π ρ ≫ pullback.fst _ _ = baseFibreι c π _ := pullback.lift_fst _ _ _
      have h4 : clsAux c π (ρ.comp φ) ≫ pullback.fst _ _ = baseFibreι c π _ := pullback.lift_fst _ _ _
      rw [h3, h4]
      rfl
    · have h2 : relMapG c π φ _ rfl ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _
      rw [Category.assoc, h2, ← Category.assoc]
      have h3 : clsAux c π ρ ≫ pullback.snd _ _ = baseFibreπ c π _ ≫
          Spec.map (CommRingCat.ofHom ρ) := pullback.lift_snd _ _ _
      have h4 : clsAux c π (ρ.comp φ) ≫ pullback.snd _ _ = baseFibreπ c π _ ≫
          Spec.map (CommRingCat.ofHom (ρ.comp φ)) := pullback.lift_snd _ _ _
      rw [h3, h4, Category.assoc, ← Spec.map_comp]
      rfl
  · rw [Category.assoc]
    have h1 : secMapG c π 𝒥 φ _ rfl b ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ ((restrictPts' 𝒥 φ _ rfl).symm b).left := pullback.lift_snd _ _ _
    rw [h1, ← Category.assoc]
    unfold clsMap
    rw [pullback.lift_snd]
    have key := restrictPts_symm_map_aux 𝒥 φ ρ b
    rw [key]
    have h2 : clsAux c π ρ ≫ pullback.snd _ _ = baseFibreπ c π _ ≫
        Spec.map (CommRingCat.ofHom ρ) := pullback.lift_snd _ _ _
    rw [h2, Category.assoc]
    rfl

section Ring

variable {S : Type u} [CommRing S] (ψS : Ab →+* S) (φS : S →+* R)

/-- `T_R ⟶ T_S` for a ring map `φS : S → R`. -/
def ringMapG : relFibre c π (φS.comp ψS) ⟶ ringFibre c π ψS :=
  pullback.map π (Spec.map (CommRingCat.ofHom (φS.comp ψS)) ≫ c.ι) π
    (Spec.map (CommRingCat.ofHom ψS) ≫ c.ι) (𝟙 _) (Spec.map (CommRingCat.ofHom φS)) (𝟙 _)
    (by simp) (by
      simp only [Category.comp_id, ← Category.assoc, ← Spec.map_comp]
      rfl)

theorem clsAux_comp_ringMapG {M : Type u} [Field M] (ρ : R →+* M) :
    (letI : Algebra (Ab) R := (φS.comp ψS).toAlgebra; clsAux c π ρ) ≫
        ringMapG c π ψS φS = ringFibreMap c π ψS (ρ.comp φS) := by
  letI : Algebra (Ab) R := (φS.comp ψS).toAlgebra
  apply pullback.hom_ext
  · have e1 : ringMapG c π ψS φS ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 _ :=
      pullback.lift_fst _ _ _
    have e2 : ringFibreMap c π ψS (ρ.comp φS) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 _ :=
      pullback.lift_fst _ _ _
    have e3 : clsAux c π ρ ≫ pullback.fst _ _ = baseFibreι c π _ := pullback.lift_fst _ _ _
    rw [Category.assoc, e1, ← Category.assoc, e3, e2]
    exact (Category.comp_id _).symm
  · have e1 : ringMapG c π ψS φS ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φS) := pullback.lift_snd _ _ _
    have e2 : ringFibreMap c π ψS (ρ.comp φS) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (ρ.comp φS)) := pullback.lift_snd _ _ _
    have e3 : clsAux c π ρ ≫ pullback.snd _ _ = baseFibreπ c π _ ≫
        Spec.map (CommRingCat.ofHom ρ) := pullback.lift_snd _ _ _
    rw [Category.assoc, e1, ← Category.assoc, e3, e2, Category.assoc, ← Spec.map_comp]
    rfl

variable (hS : φS.comp ψS = φ.comp (algebraMap (Ab) B))

/-- The class `(sec_σ)^*PB - x_R` on `T_R`. -/
def NFam (PB : (prodScheme c π 𝒥 B).picardGroup) (x : (ringFibre c π ψS).picardGroup)
    (σ : PtsAt 𝒥 ψS) : (relFibre c π (φS.comp ψS)).picardGroup :=
  pullbackPicardHom (secMapG c π 𝒥 φ (φS.comp ψS) hS.symm.symm (PtsAt.map 𝒥 φS rfl σ)) PB -
    pullbackPicardHom (ringMapG c π ψS φS) x

theorem NFam_restrict (PB : (prodScheme c π 𝒥 B).picardGroup) (x : (ringFibre c π ψS).picardGroup)
    (σ : PtsAt 𝒥 ψS) {M : Type u} [Field M] (ρ : R →+* M) :
    (letI : Algebra (Ab) R := (φS.comp ψS).toAlgebra
     pullbackPicardHom (clsAux c π ρ) (NFam c π 𝒥 φ ψS φS hS PB x σ)) =
      clsFor c π 𝒥 PB (ρ.comp φ) ((ρ.comp φS).comp ψS)
        (by rw [RingHom.comp_assoc, ← hS, RingHom.comp_assoc]) (PtsAt.map 𝒥 (ρ.comp φS) rfl σ) -
      pullbackPicardHom (ringFibreMap c π ψS (ρ.comp φS)) x := by
  letI : Algebra (Ab) R := (φS.comp ψS).toAlgebra
  unfold NFam
  rw [map_sub]
  congr 1
  · refine (pullbackPicardHom_comp_apply _ _ PB).symm.trans ?_
    rw [clsAux_comp_secMapG, L2.clsFor_eq, PtsAt.map_map]
    rfl
  · refine (pullbackPicardHom_comp_apply _ _ x).symm.trans ?_
    rw [clsAux_comp_ringMapG]

end Ring

end KLOS.Neron.Spec.G.R2.L6

end
