module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Pic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GFieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Main

set_option maxSynthPendingDepth 3

/-!
# Galois descent of degree-zero classes on a pointed fibre (L6, EXT-2)

For `ψ : k[X]_f → L` with `T_ψ` pointed, the curve `f_ψ : T_ψ → Spec L` has Abel–Jacobi data
(`exists_curveAJ_of_point`), natural in the field; the Galois descent of points of `J`
(`exists_pts_of_galois_fixed`) then descends a Galois-invariant class of `Pic⁰(T_{L''})`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.Neron.Spec.R2.L6 (specMap_comp_symm epi_specMap_of_field ptsMap_injective galois_comp_eq
  exists_pts_of_galois_fixed)

section Compat

variable {K : Type u} [Field K] {C : Scheme.{u}} (g0 : C ⟶ Spec (CommRingCat.of K))

/-- The map `C_{M'} ⟶ C_M` induced by `ρ : M → M'` with `ρ ∘ φ = φ'`. -/
def extMap {M M' : Type u} [Field M] [Field M'] (ρ : M →+* M') (φ : K →+* M) (φ' : K →+* M')
    (h : ρ.comp φ = φ') : extCurve g0 φ' ⟶ extCurve g0 φ :=
  pullback.map g0 (Spec.map (CommRingCat.ofHom φ')) g0 (Spec.map (CommRingCat.ofHom φ))
    (𝟙 _) (Spec.map (CommRingCat.ofHom ρ)) (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp, ← h]; rfl)

theorem extMap_π {M M' : Type u} [Field M] [Field M'] (ρ : M →+* M') (φ : K →+* M)
    (φ' : K →+* M') (h : ρ.comp φ = φ') :
    extMap g0 ρ φ φ' h ≫ extCurveπ g0 φ = extCurveπ g0 φ' ≫ Spec.map (CommRingCat.ofHom ρ) :=
  pullback.lift_snd _ _ _

theorem extMap_ι {M M' : Type u} [Field M] [Field M'] (ρ : M →+* M') (φ : K →+* M)
    (φ' : K →+* M') (h : ρ.comp φ = φ') :
    extMap g0 ρ φ φ' h ≫ extCurveι g0 φ = extCurveι g0 φ' := by
  refine (pullback.lift_fst _ _ _).trans (Category.comp_id _)

end Compat

section Fibre

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U) {L : Type u} [Field L] (ψ : Ab →+* L)

theorem fibreExtIso_hom_fst {M : Type u} [Field M] (φ : L →+* M) :
    (fibreExtIso c π ψ φ).hom ≫ pullback.fst π (Spec.map (CommRingCat.ofHom (φ.comp ψ)) ≫ c.ι) =
      pullback.fst _ _ ≫ pullback.fst π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) := by
  unfold fibreExtIso
  simp only [Iso.trans_hom, Category.assoc]
  erw [pullback.congrHom_hom]
  simp

/-- The compatibility of the identifications `(T_ψ)_M ≅ T_{φ ψ}` with change of field. -/
theorem extMap_fibreExtIso {M M' : Type u} [Field M] [Field M'] (ρ : M →+* M') (φ : L →+* M)
    (φ' : L →+* M') (h : ρ.comp φ = φ') :
    extMap (baseFibreπ c π ψ) ρ φ φ' h ≫ (fibreExtIso c π ψ φ).hom =
      (fibreExtIso c π ψ φ').hom ≫
        baseFibreMap c π ρ (by rw [← RingHom.comp_assoc, h]) := by
  apply pullback.hom_ext
  · have h1 := fibreExtIso_hom_fst c π ψ φ
    have h2 := fibreExtIso_hom_fst c π ψ φ'
    have h3 := extMap_ι (baseFibreπ c π ψ) ρ φ φ' h
    have h4 := baseFibreMap_ι c π ρ (ψ := φ.comp ψ) (ψ' := φ'.comp ψ)
      (by rw [← RingHom.comp_assoc, h])
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (extMap (baseFibreπ c π ψ) ρ φ φ' h ≫ ·) h1) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ pullback.fst π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)) h3) ?_
    refine Eq.trans h2.symm ?_
    exact (congrArg ((fibreExtIso c π ψ φ').hom ≫ ·) h4.symm).trans (Category.assoc _ _ _).symm
  · have h1 := fibreExtIso_hom_comp c π ψ φ
    have h2 := fibreExtIso_hom_comp c π ψ φ'
    have h3 := extMap_π (baseFibreπ c π ψ) ρ φ φ' h
    have h4 := baseFibreMap_π c π ρ (ψ := φ.comp ψ) (ψ' := φ'.comp ψ)
      (by rw [← RingHom.comp_assoc, h])
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (extMap (baseFibreπ c π ψ) ρ φ φ' h ≫ ·) h1) ?_
    refine Eq.trans h3 ?_
    refine Eq.trans (congrArg (· ≫ Spec.map (CommRingCat.ofHom ρ)) h2.symm) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    exact (congrArg ((fibreExtIso c π ψ φ').hom ≫ ·) h4.symm).trans (Category.assoc _ _ _).symm

/-- Pulling back along `extMap` after the identification `e_φ` is the identification `e_φ'` after
pulling back along `baseFibreMap`. -/
theorem pullback_extMap_fibreExtIso {M M' : Type u} [Field M] [Field M'] (ρ : M →+* M')
    (φ : L →+* M) (φ' : L →+* M') (h : ρ.comp φ = φ') (x : (baseFibre c π (φ.comp ψ)).picardGroup) :
    pullbackPicardHom (extMap (baseFibreπ c π ψ) ρ φ φ' h)
        (pullbackPicardHom (fibreExtIso c π ψ φ).hom x) =
      pullbackPicardHom (fibreExtIso c π ψ φ').hom
        (pullbackPicardHom (baseFibreMap c π ρ (by rw [← RingHom.comp_assoc, h])) x) := by
  exact (pullbackPicardHom_comp_apply _ _ x).symm.trans
    ((congrArg (fun m => pullbackPicardHom m x) (extMap_fibreExtIso c π ψ ρ φ φ' h)).trans
      (pullbackPicardHom_comp_apply _ _ x))

end Fibre

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

theorem pic0_galois_descent_aux (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) {L L'' : Type u} [Field L] [Field L''] [Algebra L L'']
    [FiniteDimensional L L''] [IsGalois L L''] (ψ : Ab →+* L)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _)
    (y : (baseFibre c π ((algebraMap L L'').comp ψ)).picardGroup)
    (hy : y ∈ KLOS.Neron.Spec.picDegZero (baseFibreπ c π ((algebraMap L L'').comp ψ)))
    (hinv : ∀ σ : L'' ≃ₐ[L] L'',
      pullbackPicardHom (baseFibreMap c π (σ : L'' →+* L'') (galois_comp_eq ψ σ)) y = y) :
    ∃ x ∈ KLOS.Neron.Spec.picDegZero (baseFibreπ c π ψ),
      pullbackPicardHom (baseFibreMap c π (algebraMap L L'') rfl) x = y := by
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
  obtain ⟨σ0, hσ0⟩ := hpt
  obtain ⟨A⟩ := exists_curveAJ_of_point (baseFibreπ c π ψ) h1 h2 h3 σ0 hσ0
  let E : ∀ {M : Type u} [Field M] (φ : L →+* M),
      Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π (φ.comp ψ))) ≃*
        Multiplicative (KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) φ)) :=
    fun {M} _ φ => picDegZeroEquiv (fibreExtIso c π ψ φ : _ ≅ baseFibre c π (φ.comp ψ))
      (baseFibreπ c π (φ.comp ψ)) _ (fibreExtIso_hom_comp c π ψ φ)
  have hE : ∀ {M : Type u} [Field M] (φ : L →+* M) (x : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π (φ.comp ψ)))),
      ((Multiplicative.toAdd (E φ x) : KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) φ)) :
        (extCurve (baseFibreπ c π ψ) φ).picardGroup) =
      pullbackPicardHom (fibreExtIso c π ψ φ).hom
        ((Multiplicative.toAdd x : KLOS.Neron.Spec.picDegZero (baseFibreπ c π (φ.comp ψ))) :
          (baseFibre c π (φ.comp ψ)).picardGroup) := fun _ _ => rfl
  have hι : KLOS.Neron.Spec.EssFT (algebraMap L L'') := by
    refine KLOS.Neron.Spec.essFT_of_finite _ ?_
    have e : (algebraMap L L'').toAlgebra = ‹Algebra L L''› :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    rw [e]; infer_instance
  let y1 : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π ((algebraMap L L'').comp ψ))) :=
    Multiplicative.ofAdd ⟨y, hy⟩
  let b : PtsAt A.J (algebraMap L L'') := A.aj (algebraMap L L'') hι (E (algebraMap L L'') y1)
  have hfix : ∀ s : L'' ≃ₐ[L] L'',
      PtsAt.map A.J (s : L'' →+* L'') (galois_comp_eq (RingHom.id L) s) b = b := by
    intro s
    have hs : (s : L'' →+* L'').comp (algebraMap L L'') = algebraMap L L'' := by
      ext a; exact s.commutes a
    have hpb : pullbackPicardHom (extMap (baseFibreπ c π ψ) (s : L'' →+* L'') (algebraMap L L'')
        (algebraMap L L'') hs) ((Multiplicative.toAdd (E (algebraMap L L'') y1) :
          KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) (algebraMap L L''))) :
          (extCurve (baseFibreπ c π ψ) (algebraMap L L'')).picardGroup) =
        ((Multiplicative.toAdd (E (algebraMap L L'') y1) :
          KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) (algebraMap L L''))) :
          (extCurve (baseFibreπ c π ψ) (algebraMap L L'')).picardGroup) := by
      rw [hE, pullback_extMap_fibreExtIso c π ψ (s : L'' →+* L'') (algebraMap L L'')
        (algebraMap L L'') hs]
      exact congrArg (pullbackPicardHom (fibreExtIso c π ψ (algebraMap L L'')).hom)
        (hinv s)
    have := A.aj_natural (algebraMap L L'') hι (s : L'' →+* L'') (algebraMap L L'') hι hs
      (extMap (baseFibreπ c π ψ) (s : L'' →+* L'') (algebraMap L L'') (algebraMap L L'') hs)
      (extMap_π _ _ _ _ _) (extMap_ι _ _ _ _ _) _ _ hpb
    simpa using this.symm
  obtain ⟨b0, hb0⟩ := exists_pts_of_galois_fixed A.J (RingHom.id L) b hfix
  have hid : KLOS.Neron.Spec.EssFT (RingHom.id L) := KLOS.Neron.Spec.essFT_of_surjective _ Function.surjective_id
  have hpt1 : ∃ σ' : Spec (CommRingCat.of L) ⟶ extCurve (baseFibreπ c π ψ) (RingHom.id L),
      σ' ≫ extCurveπ (baseFibreπ c π ψ) (RingHom.id L) = 𝟙 _ :=
    ⟨pullback.lift σ0 (𝟙 _) (by simpa using hσ0), pullback.lift_snd _ _ _⟩
  obtain ⟨x0, hx0⟩ := A.aj_surjective (RingHom.id L) hid hpt1 b0
  let x1 := (E (RingHom.id L)).symm x0
  refine ⟨((Multiplicative.toAdd x1 : KLOS.Neron.Spec.picDegZero (baseFibreπ c π ((RingHom.id L).comp ψ))) :
    (baseFibre c π ((RingHom.id L).comp ψ)).picardGroup),
    (Multiplicative.toAdd x1).2, ?_⟩
  let x1' : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π ψ)) := x1
  let z : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π ((algebraMap L L'').comp ψ))) :=
    picBC h c (algebraMap L L'') rfl x1'
  have hx0' : E (RingHom.id L) x1 = x0 := (E (RingHom.id L)).apply_symm_apply x0
  have hcomp : (algebraMap L L'').comp (RingHom.id L) = algebraMap L L'' := rfl
  have hpb : pullbackPicardHom (extMap (baseFibreπ c π ψ) (algebraMap L L'') (RingHom.id L)
      (algebraMap L L'') hcomp) ((Multiplicative.toAdd x0 : KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ)
        (RingHom.id L))) : (extCurve (baseFibreπ c π ψ) (RingHom.id L)).picardGroup) =
      ((Multiplicative.toAdd (E (algebraMap L L'') z) :
        KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) (algebraMap L L''))) :
        (extCurve (baseFibreπ c π ψ) (algebraMap L L'')).picardGroup) := by
    rw [← hx0', hE, hE]
    exact pullback_extMap_fibreExtIso c π ψ (algebraMap L L'') (RingHom.id L)
      (algebraMap L L'') hcomp _
  have hnat := A.aj_natural (RingHom.id L) hid (algebraMap L L'') (algebraMap L L'') hι hcomp
    (extMap (baseFibreπ c π ψ) (algebraMap L L'') (RingHom.id L) (algebraMap L L'') hcomp)
    (extMap_π _ _ _ _ _) (extMap_ι _ _ _ _ _) _ _ hpb
  have hz : A.aj (algebraMap L L'') hι (E (algebraMap L L'') z) = b := by
    simp only [ofAdd_toAdd] at hnat
    rw [hnat, hx0, hb0]
  have hzy : z = y1 := (E (algebraMap L L'')).injective (A.aj_injective _ hι (hz.trans rfl))
  have := congrArg (fun w => ((Multiplicative.toAdd w : KLOS.Neron.Spec.picDegZero _) : (baseFibre c π
    ((algebraMap L L'').comp ψ)).picardGroup)) hzy
  exact this

/-- **EXT-1**: `Pic⁰(T_ψ) → Pic⁰(T_{ψ'})` has trivial kernel for an essentially finite type field
extension `ρ : L → L'`, from the Abel–Jacobi data of the curve `T_ψ / L` (`exists_curveAJ`). -/
theorem pic0_baseChange_ker_aux (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) {L L' : Type u} [Field L] [Field L']
    {ψ : Ab →+* L} {ψ' : Ab →+* L'} (ρ : L →+* L')
    (hρ : ρ.comp ψ = ψ') (hρe : KLOS.Neron.Spec.EssFT ρ) {x : (baseFibre c π ψ).picardGroup}
    (hx : x ∈ KLOS.Neron.Spec.picDegZero (baseFibreπ c π ψ))
    (h0 : pullbackPicardHom (baseFibreMap c π ρ hρ) x = 0) : x = 0 := by
  subst hρ
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
  obtain ⟨A⟩ := exists_curveAJ (baseFibreπ c π ψ) h1 h2 h3
  let E : ∀ {M : Type u} [Field M] (φ : L →+* M),
      Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π (φ.comp ψ))) ≃*
        Multiplicative (KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) φ)) :=
    fun {M} _ φ => picDegZeroEquiv (fibreExtIso c π ψ φ : _ ≅ baseFibre c π (φ.comp ψ))
      (baseFibreπ c π (φ.comp ψ)) _ (fibreExtIso_hom_comp c π ψ φ)
  have hE : ∀ {M : Type u} [Field M] (φ : L →+* M) (x : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π (φ.comp ψ)))),
      ((Multiplicative.toAdd (E φ x) : KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) φ)) :
        (extCurve (baseFibreπ c π ψ) φ).picardGroup) =
      pullbackPicardHom (fibreExtIso c π ψ φ).hom
        ((Multiplicative.toAdd x : KLOS.Neron.Spec.picDegZero (baseFibreπ c π (φ.comp ψ))) :
          (baseFibre c π (φ.comp ψ)).picardGroup) := fun _ _ => rfl
  have hid : KLOS.Neron.Spec.EssFT (RingHom.id L) := KLOS.Neron.Spec.essFT_of_surjective _ Function.surjective_id
  let x1 : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π ((RingHom.id L).comp ψ))) :=
    Multiplicative.ofAdd ⟨x, hx⟩
  let z : Multiplicative (KLOS.Neron.Spec.picDegZero (baseFibreπ c π (ρ.comp ψ))) :=
    picBC h c ρ rfl (Multiplicative.ofAdd ⟨x, hx⟩)
  have hz1 : z = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact h0
  have hcomp : ρ.comp (RingHom.id L) = ρ := rfl
  have hpb : pullbackPicardHom (extMap (baseFibreπ c π ψ) ρ (RingHom.id L) ρ hcomp)
      ((Multiplicative.toAdd (E (RingHom.id L) x1) : KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ)
        (RingHom.id L))) : (extCurve (baseFibreπ c π ψ) (RingHom.id L)).picardGroup) =
      ((Multiplicative.toAdd (E ρ z) : KLOS.Neron.Spec.picDegZero (extCurveπ (baseFibreπ c π ψ) ρ)) :
        (extCurve (baseFibreπ c π ψ) ρ).picardGroup) := by
    rw [hE, hE]
    exact pullback_extMap_fibreExtIso c π ψ ρ (RingHom.id L) ρ hcomp _
  have hnat := A.aj_natural (RingHom.id L) hid ρ ρ hρe hcomp
    (extMap (baseFibreπ c π ψ) ρ (RingHom.id L) ρ hcomp)
    (extMap_π _ _ _ _ _) (extMap_ι _ _ _ _ _) _ _ hpb
  simp only [ofAdd_toAdd] at hnat
  rw [hz1, map_one, map_one] at hnat
  have h1' : A.aj (RingHom.id L) hid (E (RingHom.id L) x1) = 1 :=
    ptsMap_injective A.J ρ hcomp (hnat.symm.trans (map_one _).symm)
  have h2' : E (RingHom.id L) x1 = 1 :=
    A.aj_injective _ hid (h1'.trans (map_one _).symm)
  have h3' : x1 = 1 := (E (RingHom.id L)).injective (h2'.trans (map_one _).symm)
  have := congrArg (fun w => ((Multiplicative.toAdd w : KLOS.Neron.Spec.picDegZero _) : (baseFibre c π
    ((RingHom.id L).comp ψ)).picardGroup)) h3'
  exact this

end Main

end KLOS.Neron.Spec.G.R2.L6

end
