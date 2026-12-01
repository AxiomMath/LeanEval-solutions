module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3bBCDCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3bBCDDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bBCDDesc

set_option maxSynthPendingDepth 3

/-!
# Steps B, C, D of `badLocus_isConstructible`

Notation: `Y = Spec B`, `𝒥_B = restrictGrpObj B 𝒥`, `S = 𝒥_B ×_Y 𝒥_B`, `T_S = T_B ×_Y S`,
`N = g₁^*PB - g₂^*PB ∈ Pic T_S` (`gᵢ : T_S → T_B ×_Y 𝒥_B` via the i-th projection of `S`).

* (B) `N` has degree `0` on every fibre of `T_S → S`;
* (C) the bad locus is the image in `Spec B` of `Z ∖ Δ`, `Z = {s | N|_{T_s} = 0}` (closed by leaf A),
  `Δ` the diagonal;
* (D) Chevalley.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Topology
  Stacks.SheafOfModules KLOS.Neron.Spec

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.BCD

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec.G

section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
  {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)

/-- A point of the target of a closed immersion lying in its range lifts its residue field point. -/
theorem exists_lift_residueField {Z S : Scheme.{u}} (Δ : Z ⟶ S) [IsClosedImmersion Δ] (d : Z) :
    ∃ j : Spec (S.residueField (Δ d)) ⟶ Z, j ≫ Δ = S.fromSpecResidueField (Δ d) := by
  have hne : Nonempty (Δ.fiber (Δ d)) := by
    have : d ∈ Set.range (Δ.fiberι (Δ d)) := by rw [Scheme.Hom.range_fiberι]; rfl
    obtain ⟨x, _⟩ := this
    exact ⟨x⟩
  obtain ⟨x⟩ := hne
  haveI : IsClosedImmersion (Δ.fiberToSpecResidueField (Δ d)) :=
    inferInstanceAs (IsClosedImmersion (pullback.snd Δ (S.fromSpecResidueField (Δ d))))
  haveI : Surjective (Δ.fiberToSpecResidueField (Δ d)) :=
    ⟨fun y => ⟨x, Subsingleton.elim _ _⟩⟩
  haveI := isIso_of_isClosedImmersion_of_surjective (Δ.fiberToSpecResidueField (Δ d))
  refine ⟨inv (Δ.fiberToSpecResidueField (Δ d)) ≫ Δ.fiberι (Δ d), ?_⟩
  have := (IsPullback.of_hasPullback Δ (S.fromSpecResidueField (Δ d))).w
  rw [Category.assoc]
  erw [this]
  exact IsIso.inv_hom_id_assoc (Δ.fiberToSpecResidueField (Δ d)) _

variable [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]

instance : IsClosedImmersion (pullback.diagonal (JB P).hom) := by
  haveI : IsProper (JB P).hom := inferInstanceAs (IsProper (pullback.snd 𝒥.hom (specAlg _ _)))
  infer_instance

theorem fst_eq_snd_of_mem_Dloc {s : SS P} (hs : s ∈ Dloc P) :
    (SS P).fromSpecResidueField s ≫ pullback.fst _ _ =
      (SS P).fromSpecResidueField s ≫ (pullback.snd _ _ : SS P ⟶ _) := by
  obtain ⟨d, rfl⟩ := hs
  obtain ⟨j, hj⟩ := exists_lift_residueField (pullback.diagonal (JB P).hom) d
  rw [← hj]
  simp

theorem mem_Dloc_of_fst_eq_snd {s : SS P}
    (h : (SS P).fromSpecResidueField s ≫ pullback.fst _ _ =
      (SS P).fromSpecResidueField s ≫ (pullback.snd _ _ : SS P ⟶ _)) : s ∈ Dloc P := by
  have h1 : (SS P).fromSpecResidueField s =
      ((SS P).fromSpecResidueField s ≫ pullback.fst _ _) ≫ pullback.diagonal (JB P).hom := by
    apply pullback.hom_ext
    · simp
    · simp [h]
  refine ⟨((SS P).fromSpecResidueField s ≫ pullback.fst _ _).base
    (IsLocalRing.closedPoint ((SS P).residueField s)), ?_⟩
  have e := Scheme.Hom.comp_apply ((SS P).fromSpecResidueField s ≫ pullback.fst _ _)
    (pullback.diagonal (JB P).hom) (IsLocalRing.closedPoint ((SS P).residueField s))
  rw [← h1] at e
  have e2 : (SS P).fromSpecResidueField s (IsLocalRing.closedPoint ((SS P).residueField s)) = s :=
    Scheme.fromSpecResidueField_apply s _
  rw [e2] at e
  exact e.symm

theorem tilde_injective {L : Type u} [Field L] (β : P.cov.B →+* L)
    (b b' : PtsAt 𝒥 (β.comp (algebraMap (Ab') P.cov.B)))
    (h : tilde P β b = tilde P β b') : b = b' := by
  have : (restrictPts 𝒥 β).symm b = (restrictPts 𝒥 β).symm b' := Over.OverMorphism.ext h
  exact (restrictPts 𝒥 β).symm.injective this

theorem uPair_comp_fst_eq_snd {L : Type u} [Field L] (β : P.cov.B →+* L)
    (b b' : PtsAt 𝒥 (β.comp (algebraMap (Ab') P.cov.B)))
    (hD : uPair P β b b' (IsLocalRing.closedPoint L) ∈ Dloc P) : b = b' := by
  have h1 := fst_eq_snd_of_mem_Dloc P hD
  have h2 := (SS P).descResidueField_stalkClosedPointTo_fromSpecResidueField L
    (uPair P β b b')
  apply tilde_injective P β
  rw [← uPair_fst P β b b', ← uPair_snd P β b b', ← h2, Category.assoc, Category.assoc, h1]

/-- **(C)** `Bad = image of Z ∖ Δ`. -/
theorem badLocusAux_eq (h : GSetting k Cb U T cb j π) :
    badLocusAux P = {q | ∃ s ∈ Zloc P \ Dloc P, (sY P).base s = q} := by
  obtain ⟨hs, hp, hc⟩ := fS_hyps P h
  ext q
  constructor
  · rintro ⟨L, _, β, hker, hE, hnon⟩
    simp only [Function.Injective, not_forall] at hnon
    obtain ⟨b, b', hcls, hne⟩ := hnon
    refine ⟨uPair P β b b' (IsLocalRing.closedPoint L), ⟨?_, fun hD => hne (uPair_comp_fst_eq_snd P β b b' hD)⟩, ?_⟩
    · exact KLOS.Neron.Spec.R2.BCD.fibre_trivial_of_field_ext (fS P) hs hp hc (Nb P) (Nb_deg P h) (uPair P β b b') _ _
        (isPullback_vPair P β b b') (by rw [pullback_vPair_Nb, hcls, sub_self])
    · refine PrimeSpectrum.ext ?_
      exact (ker_eq_of_point P β (uPair P β b b') (uPair_sY P β b b') _ rfl).symm.trans hker
  · rintro ⟨s, ⟨hZ, hD⟩, rfl⟩
    obtain ⟨β, b, b', hu⟩ := exists_pair P ((SS P).fromSpecResidueField s)
    have hβ : (SS P).fromSpecResidueField s ≫ sY P = Spec.map (CommRingCat.ofHom β) := by
      rw [← hu]; exact uPair_sY P β b b'
    have hker := ker_eq_of_point P β _ hβ s (Scheme.fromSpecResidueField_apply s _)
    refine ⟨(SS P).residueField s, inferInstance, β, hker, ?_, ?_⟩
    · haveI := lft_specB P
      haveI : LocallyOfFiniteType (sY P) := inferInstance
      haveI : LocallyOfFiniteType (sY P ≫ Spec.map (CommRingCat.ofHom (algebraMap (Ab') P.cov.B))) :=
        inferInstance
      exact essFT_of_point (sY P ≫ Spec.map (CommRingCat.ofHom (algebraMap (Ab') P.cov.B)))
        s _ (by rw [← Category.assoc, hβ]; exact Spec.map_comp (CommRingCat.ofHom (algebraMap (Ab') P.cov.B)) (CommRingCat.ofHom β))
    · intro hinj
      have hpull := isPullback_vPair P β b b'
      rw [hu] at hpull
      let w : baseFibre c' π (β.comp (algebraMap (Ab') P.cov.B)) ⟶
          (fS P).fiber s := pullback.lift (vPair P β b b')
        (baseFibreπ c' π (β.comp (algebraMap (Ab') P.cov.B))) hpull.w
      have hw : w ≫ (fS P).fiberι s = vPair P β b b' := pullback.lift_fst _ _ _
      have h0 : cls c' π 𝒥 P.PB β b - cls c' π 𝒥 P.PB β b' = 0 := by
        rw [← pullback_vPair_Nb, ← hw, pullbackPicardHom_comp_apply]
        have : pullbackPicardHom ((fS P).fiberι s) (Nb P) = 0 := hZ
        rw [this, map_zero]
      have hbb : b = b' := hinj (sub_eq_zero.1 h0)
      subst hbb
      apply hD
      apply mem_Dloc_of_fst_eq_snd
      rw [← hu]
      exact (uPair_fst P β b b).trans (uPair_snd P β b b).symm

end Setup

end KLOS.Neron.Spec.G.R2.BCD

end
