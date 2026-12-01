module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadWire

set_option maxSynthPendingDepth 3

/-!
# Gluing: from a good open `U₀ ⊆ 𝔸¹_k` to the data of a `KModel`

Purely formal consequences of the pullback structure `X ≅ X₀ ×_{𝔸¹_k} 𝔸¹_K`.  Fix `k ⊆ K`,
`f₀ : X₀ ⟶ 𝔸¹_k`, `fK : X ⟶ 𝔸¹_K` and an open `U₀ ⊆ 𝔸¹_k`, and take
`U = U₀`, `T = f₀⁻¹ U₀`, `j = U₀ ↪ 𝔸¹_k ↪ ℙ¹_k`, `π = f₀|_{U₀}`, `U_K = lineBC⁻¹ U₀ =: Uo`.
The key square is `glue_left_square`: `fK⁻¹ Uo = T ×_U Uo`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

theorem smoothRel_of_comp_mono {n : ℕ} {T U Y : Scheme.{u}} (π : T ⟶ U) (ι : U ⟶ Y) [Mono ι]
    (h : SmoothOfRelativeDimension n (π ≫ ι)) : SmoothOfRelativeDimension n π := by
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} n
  have hpb : IsPullback (𝟙 T) π (π ≫ ι) ι := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension n)
    hpb h

theorem isProjectiveMorphism_of_isPullback {P X Y Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (hf : IsProjectiveMorphism f) :
    IsProjectiveMorphism b := by
  have h1 := hf.baseChange g
  obtain ⟨n, i, hi, hif⟩ := h1
  have e : h.isoPullback.hom ≫ pullback.snd f g = b := h.isoPullback_hom_snd
  refine ⟨n, h.isoPullback.hom ≫ i, ?_, ?_⟩
  · have := hi
    infer_instance
  · rw [Category.assoc, hif, e]

theorem connected_of_isPullback {P X Y Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    ConnectedSpace (pullback f g : Scheme.{u}) ↔ ConnectedSpace P :=
  (Scheme.homeoOfIso h.isoPullback).symm.connectedSpace_iff

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

@[reassoc (attr := simp)]
theorem ratPtK_fst_glue {U : Scheme.{u}} {p : U ⟶ Spec (.of k)} (u : RatPt p) :
    ratPtK (K := K) u ≫ pullback.fst p (KLOS.Descent.specExt k K) =
      KLOS.Descent.specExt k K ≫ u.1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem ratPtK_snd_glue {U : Scheme.{u}} {p : U ⟶ Spec (.of k)} (u : RatPt p) :
    ratPtK (K := K) u ≫ pullback.snd p (KLOS.Descent.specExt k K) = 𝟙 _ :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem toUK_fst_glue {U T : Scheme.{u}} (p : U ⟶ Spec (.of k)) (π : T ⟶ U) :
    toUK p π K ≫ pullback.fst p (KLOS.Descent.specExt k K) =
      pullback.fst (π ≫ p) (KLOS.Descent.specExt k K) ≫ π :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem toUK_snd_glue {U T : Scheme.{u}} (p : U ⟶ Spec (.of k)) (π : T ⟶ U) :
    toUK p π K ≫ pullback.snd p (KLOS.Descent.specExt k K) =
      pullback.snd (π ≫ p) (KLOS.Descent.specExt k K) :=
  pullback.lift_snd _ _ _

/-- The open immersion `U₀ ↪ 𝔸¹_k ↪ ℙ¹_k`. -/
def glueJ (U₀ : (Line k).Opens) : U₀.toScheme ⟶ P1 k := U₀.ι ≫ lineChart k

/-- The open `U_K = U₀ ×_k K ⊆ 𝔸¹_K`. -/
abbrev glueUo (K : Type u) [Field K] [Algebra k K] (U₀ : (Line k).Opens) : (Line K).Opens :=
  lineBC k K ⁻¹ᵁ U₀

theorem glueJ_toSpec (U₀ : (Line k).Opens) : glueJ U₀ ≫ P1.toSpec k = U₀.ι ≫ Line.toSpec k := by
  simp [glueJ, lineChart_toSpec]

section

variable {X₀ X : Scheme.{u}} (f₀ : X₀ ⟶ Line k) (U₀ : (Line k).Opens)
  (q : X ⟶ X₀) (fK : X ⟶ Line K) (hS : IsPullback q fK f₀ (lineBC k K))

/-- `W' = fK⁻¹ Uo ⟶ T = f₀⁻¹ U₀`. -/
def glueα : (fK ⁻¹ᵁ glueUo K U₀).toScheme ⟶ (f₀ ⁻¹ᵁ U₀).toScheme :=
  IsOpenImmersion.lift (f₀ ⁻¹ᵁ U₀).ι ((fK ⁻¹ᵁ glueUo K U₀).ι ≫ q) (by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    show f₀.base (q.base ((fK ⁻¹ᵁ glueUo K U₀).ι.base w)) ∈ U₀
    have h1 : f₀.base (q.base ((fK ⁻¹ᵁ glueUo K U₀).ι.base w)) =
        (lineBC k K).base (fK.base ((fK ⁻¹ᵁ glueUo K U₀).ι.base w)) := by
      have := congrArg (fun φ => φ.base ((fK ⁻¹ᵁ glueUo K U₀).ι.base w)) hS.w
      simpa using this
    rw [h1]
    exact w.2)

@[reassoc (attr := simp)]
theorem glueα_ι : glueα f₀ U₀ q fK hS ≫ (f₀ ⁻¹ᵁ U₀).ι = (fK ⁻¹ᵁ glueUo K U₀).ι ≫ q :=
  IsOpenImmersion.lift_fac _ _ _

/-- The left square: `fK⁻¹ Uo = T ×_U Uo`. -/
theorem glue_left_square :
    IsPullback (glueα f₀ U₀ q fK hS) (fK ∣_ glueUo K U₀) (f₀ ∣_ U₀) (lineBC k K ∣_ U₀) := by
  have hd : IsPullback (fK ∣_ glueUo K U₀) (fK ⁻¹ᵁ glueUo K U₀).ι (glueUo K U₀).ι fK :=
    isPullback_morphismRestrict fK _
  have hrect := (hd.paste_vert hS.flip).flip
  have hc : (glueUo K U₀).ι ≫ lineBC k K = (lineBC k K ∣_ U₀) ≫ U₀.ι :=
    (morphismRestrict_ι _ _).symm
  have hq : (fK ⁻¹ᵁ glueUo K U₀).ι ≫ q = glueα f₀ U₀ q fK hS ≫ (f₀ ⁻¹ᵁ U₀).ι :=
    (glueα_ι f₀ U₀ q fK hS).symm
  rw [hc, hq] at hrect
  refine IsPullback.of_right hrect ?_ (isPullback_morphismRestrict f₀ U₀).flip
  rw [← cancel_mono U₀.ι]
  simp only [Category.assoc, morphismRestrict_ι]
  rw [glueα_ι_assoc]
  have := morphismRestrict_ι_assoc fK (glueUo K U₀) (lineBC k K)
  erw [this]
  rw [hS.w]

/-- The right square: `U_K = U ×_k K`. -/
theorem glue_right_square (U₀ : (Line k).Opens) :
    IsPullback (lineBC k K ∣_ U₀) ((glueUo K U₀).ι ≫ Line.toSpec K) (U₀.ι ≫ Line.toSpec k)
      (KLOS.Descent.specExt k K) :=
  (isPullback_morphismRestrict (lineBC k K) U₀).paste_vert (lineBC_isPullback k K)

/-- The outer square: `fK⁻¹ Uo = T ×_k K`. -/
theorem glue_outer_square :
    IsPullback (glueα f₀ U₀ q fK hS)
      ((fK ∣_ glueUo K U₀) ≫ (glueUo K U₀).ι ≫ Line.toSpec K)
      ((f₀ ∣_ U₀) ≫ U₀.ι ≫ Line.toSpec k) (KLOS.Descent.specExt k K) :=
  (glue_left_square f₀ U₀ q fK hS).paste_vert (glue_right_square U₀)

end

section

variable {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Line k) (U₀ : (Line k).Opens)

/-- `Setting k U T j π` for `U = U₀`, `T = f₀⁻¹U₀`, `π = f₀|_{U₀}`. -/
theorem glue_setting (hne : (U₀ : Set (Line k)).Nonempty) (hproj : IsProjectiveMorphism f₀)
    (hsm : SmoothOver 1 f₀ U₀) (hconn : ConnOver f₀ U₀) :
    Setting k U₀.toScheme (f₀ ⁻¹ᵁ U₀).toScheme (glueJ U₀) (f₀ ∣_ U₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold glueJ; infer_instance
  · exact ⟨⟨hne.some, hne.some_mem⟩⟩
  · intro h
    refine lineChart_not_surjective k fun x => ?_
    obtain ⟨y, hy⟩ := h x
    exact ⟨U₀.ι.base y, hy⟩
  · unfold SmoothOver at hsm
    rw [← morphismRestrict_ι] at hsm
    exact smoothRel_of_comp_mono (f₀ ∣_ U₀) U₀.ι hsm
  · exact isProjectiveMorphism_of_isPullback (isPullback_morphismRestrict f₀ U₀).flip hproj
  · intro E _ y
    have h1 := (IsPullback.of_hasPullback (f₀ ∣_ U₀) y).paste_horiz
      (isPullback_morphismRestrict f₀ U₀).flip
    exact (connected_of_isPullback h1).1 (hconn E (y ≫ U₀.ι) fun x => (y.base x).2)

/-- The identification `eU : U_K ≅ Uo` (`U_K = U ×_k K`), compatible with the maps to `𝔸¹_K`,
`Spec K` and `𝔸¹_k`, and sending the `K`-point attached to a `k`-point `u` to the `K`-point attached
to the same element of `k`. -/
theorem glue_eU :
    ∃ eU : pullback (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≅
        (glueUo K U₀).toScheme,
      eU.hom ≫ (glueUo K U₀).ι ≫ Line.toSpec K =
        pullback.snd (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ∧
      eU.hom ≫ (glueUo K U₀).ι ≫ lineBC k K =
        pullback.fst (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≫ U₀.ι ∧
      ∀ u : RatPt (glueJ U₀ ≫ P1.toSpec k), ∃ a : k, u.1 ≫ U₀.ι = ratLine k a ∧
        ratPtK (K := K) u ≫ eU.hom ≫ (glueUo K U₀).ι = ratLine K (algebraMap k K a) := by
  have hR : IsPullback (lineBC k K ∣_ U₀) ((glueUo K U₀).ι ≫ Line.toSpec K)
      (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) := by
    rw [glueJ_toSpec]; exact glue_right_square U₀
  have hc : (glueUo K U₀).ι ≫ lineBC k K = (lineBC k K ∣_ U₀) ≫ U₀.ι :=
    (morphismRestrict_ι _ _).symm
  have h1 : hR.isoPullback.inv ≫ (glueUo K U₀).ι ≫ Line.toSpec K =
      pullback.snd (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) := by
    have := hR.isoPullback_inv_snd
    simpa using this
  have h2 : hR.isoPullback.inv ≫ (glueUo K U₀).ι ≫ lineBC k K =
      pullback.fst (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≫ U₀.ι := by
    rw [hc, ← Category.assoc, hR.isoPullback_inv_fst]
  refine ⟨hR.isoPullback.symm, h1, h2, fun u => ?_⟩
  -- the `k`-point
  have hu : (u.1 ≫ U₀.ι) ≫ Line.toSpec k = 𝟙 _ := by
    rw [Category.assoc, ← glueJ_toSpec]; exact u.2
  set c := (u.1 ≫ U₀.ι).appTop (AffineSpace.coord (Spec (.of k)) PUnit.unit) with hc'
  set a : k := (Scheme.ΓSpecIso (.of k)).hom c with ha
  have hua : u.1 ≫ U₀.ι = ratLine k a := by
    apply AffineSpace.hom_ext
    · rw [hu, ratLine_toSpec]
    · intro i
      rw [ratLine_appTop_coord]
      obtain rfl : i = PUnit.unit := Subsingleton.elim _ _
      change c = _
      simp [algebraMapΓ, ha]
  refine ⟨a, hua, ?_⟩
  refine (lineBC_isPullback k K).hom_ext ?_ ?_
  · simp only [Category.assoc, Iso.symm_hom]
    rw [h2, ratLine_comp_lineBC, ← hua, ratPtK_fst_glue_assoc]
  · simp only [Category.assoc, Iso.symm_hom]
    rw [h1, ratPtK_snd_glue, ratLine_toSpec]

/-- The pullback square exhibiting `X ≅ X₀ ×_{𝔸¹_k} 𝔸¹_K`. -/
theorem glue_isPullback {X : Scheme.{u}} (Ψ : X ≅ pullback f₀ (lineBC k K)) :
    IsPullback (Ψ.hom ≫ pullback.fst f₀ (lineBC k K)) (Ψ.hom ≫ pullback.snd f₀ (lineBC k K))
      f₀ (lineBC k K) :=
  IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ Ψ rfl rfl

/-- The identification `e : T_K ≅ W = Γ|_{Uo}`, compatible with the projections to `Uo`
(abstract form). -/
theorem glue_e_aux {X : Scheme.{u}} (q : X ⟶ X₀) (fK : X ⟶ Line K)
    (hS : IsPullback q fK f₀ (lineBC k K))
    (eU : pullback (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≅ (glueUo K U₀).toScheme)
    (h1 : eU.hom ≫ (glueUo K U₀).ι ≫ Line.toSpec K =
        pullback.snd (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K))
    (h2 : eU.hom ≫ (glueUo K U₀).ι ≫ lineBC k K =
        pullback.fst (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≫ U₀.ι) :
    ∃ e : KLOS.Descent.baseChangeK (glueJ U₀ ≫ P1.toSpec k) (f₀ ∣_ U₀) K ≅
        (fK ⁻¹ᵁ glueUo K U₀).toScheme,
      e.hom ≫ (fK ⁻¹ᵁ glueUo K U₀).ι ≫ fK =
        toUK (glueJ U₀ ≫ P1.toSpec k) (f₀ ∣_ U₀) K ≫ eU.hom ≫ (glueUo K U₀).ι := by
  have hO : IsPullback (glueα f₀ U₀ q fK hS)
      ((fK ∣_ glueUo K U₀) ≫ (glueUo K U₀).ι ≫ Line.toSpec K)
      ((f₀ ∣_ U₀) ≫ glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) := by
    rw [glueJ_toSpec]; exact glue_outer_square f₀ U₀ q fK hS
  refine ⟨hO.isoPullback.symm, ?_⟩
  have key : (fK ⁻¹ᵁ glueUo K U₀).ι ≫ fK ≫ lineBC k K =
      glueα f₀ U₀ q fK hS ≫ (f₀ ∣_ U₀) ≫ U₀.ι := by
    have e1 := glueα_ι f₀ U₀ q fK hS
    calc (fK ⁻¹ᵁ glueUo K U₀).ι ≫ fK ≫ lineBC k K
        = (fK ⁻¹ᵁ glueUo K U₀).ι ≫ q ≫ f₀ := by rw [hS.w]
      _ = (glueα f₀ U₀ q fK hS ≫ (f₀ ⁻¹ᵁ U₀).ι) ≫ f₀ := by rw [e1, Category.assoc]
      _ = glueα f₀ U₀ q fK hS ≫ (f₀ ∣_ U₀) ≫ U₀.ι := by
        rw [Category.assoc, ← morphismRestrict_ι f₀ U₀]
  refine (lineBC_isPullback k K).hom_ext ?_ ?_
  · simp only [Category.assoc, Iso.symm_hom]
    rw [key, hO.isoPullback_inv_fst_assoc]
    rw [h2, toUK_fst_glue_assoc]
  · simp only [Category.assoc, Iso.symm_hom]
    have hb : (fK ⁻¹ᵁ glueUo K U₀).ι ≫ fK ≫ Line.toSpec K =
        (fK ∣_ glueUo K U₀) ≫ (glueUo K U₀).ι ≫ Line.toSpec K := by
      rw [← Category.assoc (fK ∣_ glueUo K U₀), morphismRestrict_ι, Category.assoc]
    rw [h1, toUK_snd_glue, hb]
    exact hO.isoPullback_inv_snd

/-- The identification `e : T_K ≅ W = Γ|_{Uo}`, compatible with the projections to `Uo`. -/
theorem glue_e {X : Scheme.{u}} (fK : X ⟶ Line K) (Ψ : X ≅ pullback f₀ (lineBC k K))
    (hΨ : Ψ.hom ≫ pullback.snd f₀ (lineBC k K) = fK)
    (eU : pullback (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≅ (glueUo K U₀).toScheme)
    (h1 : eU.hom ≫ (glueUo K U₀).ι ≫ Line.toSpec K =
        pullback.snd (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K))
    (h2 : eU.hom ≫ (glueUo K U₀).ι ≫ lineBC k K =
        pullback.fst (glueJ U₀ ≫ P1.toSpec k) (KLOS.Descent.specExt k K) ≫ U₀.ι) :
    ∃ e : KLOS.Descent.baseChangeK (glueJ U₀ ≫ P1.toSpec k) (f₀ ∣_ U₀) K ≅
        (fK ⁻¹ᵁ glueUo K U₀).toScheme,
      e.hom ≫ (fK ⁻¹ᵁ glueUo K U₀).ι ≫ fK =
        toUK (glueJ U₀ ≫ P1.toSpec k) (f₀ ∣_ U₀) K ≫ eU.hom ≫ (glueUo K U₀).ι := by
  subst hΨ
  exact glue_e_aux f₀ U₀ _ _ (glue_isPullback f₀ Ψ) eU h1 h2

theorem glue_smooth_aux {X : Scheme.{u}} (q : X ⟶ X₀) (fK : X ⟶ Line K)
    (hS : IsPullback q fK f₀ (lineBC k K)) (hsm : SmoothOver 1 f₀ U₀) :
    SmoothOver 1 fK (glueUo K U₀) := by
  have hL := glue_left_square f₀ U₀ q fK hS
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1
  have hπ : SmoothOfRelativeDimension 1 (f₀ ∣_ U₀) := by
    unfold SmoothOver at hsm
    rw [← morphismRestrict_ι] at hsm
    exact smoothRel_of_comp_mono (f₀ ∣_ U₀) U₀.ι hsm
  have ha : SmoothOfRelativeDimension 1 (fK ∣_ glueUo K U₀) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension 1)
      hL hπ
  unfold SmoothOver
  rw [← morphismRestrict_ι]
  have := smoothOfRelativeDimension_comp 1 0 (fK ∣_ glueUo K U₀) (glueUo K U₀).ι
  simpa using this

/-- Smoothness over `U₀` descends along the base change: `fK` is smooth over `Uo`. -/
theorem glue_smooth {X : Scheme.{u}} (fK : X ⟶ Line K) (Ψ : X ≅ pullback f₀ (lineBC k K))
    (hΨ : Ψ.hom ≫ pullback.snd f₀ (lineBC k K) = fK) (hsm : SmoothOver 1 f₀ U₀) :
    SmoothOver 1 fK (glueUo K U₀) := by
  subst hΨ
  exact glue_smooth_aux f₀ U₀ _ _ (glue_isPullback f₀ Ψ) hsm

end

end KLOS.Lsim

end
