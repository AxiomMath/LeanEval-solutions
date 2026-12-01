module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.KModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.FibreKey

set_option maxSynthPendingDepth 3

/-!
# Fibres of `T_K → U_K` over the `K`-point `u_K`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

section

variable {U T : Scheme.{u}} {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

@[reassoc (attr := simp)]
theorem toUK_fst_fm (p : U ⟶ Spec (.of k)) (π : T ⟶ U) :
    toUK p π K ≫ pullback.fst p (KLOS.Descent.specExt k K) =
      pullback.fst (π ≫ p) (KLOS.Descent.specExt k K) ≫ π :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem toUK_snd_fm (p : U ⟶ Spec (.of k)) (π : T ⟶ U) :
    toUK p π K ≫ pullback.snd p (KLOS.Descent.specExt k K) =
      pullback.snd (π ≫ p) (KLOS.Descent.specExt k K) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem ratPtK_fst_fm {p : U ⟶ Spec (.of k)} (u : RatPt p) :
    ratPtK (K := K) u ≫ pullback.fst p (KLOS.Descent.specExt k K) =
      KLOS.Descent.specExt k K ≫ u.1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem ratPtK_snd_fm {p : U ⟶ Spec (.of k)} (u : RatPt p) :
    ratPtK (K := K) u ≫ pullback.snd p (KLOS.Descent.specExt k K) = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem isPullback_toUK (p : U ⟶ Spec (.of k)) (π : T ⟶ U) :
    IsPullback (pullback.fst (π ≫ p) (KLOS.Descent.specExt k K)) (toUK p π K) π
      (pullback.fst p (KLOS.Descent.specExt k K)) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd p (KLOS.Descent.specExt k K)) ?_ ?_
    (IsPullback.of_hasPullback p (KLOS.Descent.specExt k K))
  · rw [toUK_snd_fm]
    exact IsPullback.of_hasPullback _ _
  · simp

@[reassoc (attr := simp)]
theorem fibreKι_fst (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (u : RatPt p) :
    KLOS.Descent.fibreKι p π u.1 u.2 K ≫ pullback.fst (π ≫ p) (KLOS.Descent.specExt k K) =
      pullback.fst _ _ ≫ KLOS.Neron.fibreι π u.1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fibreKι_snd (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (u : RatPt p) :
    KLOS.Descent.fibreKι p π u.1 u.2 K ≫ pullback.snd (π ≫ p) (KLOS.Descent.specExt k K) =
      pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem isPullback_fibreKι (p : U ⟶ Spec (.of k)) (π : T ⟶ U) (u : RatPt p) :
    IsPullback (KLOS.Descent.fibreKι p π u.1 u.2 K)
      (pullback.snd (KLOS.Neron.Spec.fibreStructure π u.1) (KLOS.Descent.specExt k K))
      (toUK p π K) (ratPtK u) := by
  have Y : IsPullback (KLOS.Neron.fibreι π u.1) (KLOS.Neron.Spec.fibreStructure π u.1) π u.1 :=
    IsPullback.of_hasPullback π u.1
  have Z : IsPullback (pullback.fst (KLOS.Neron.Spec.fibreStructure π u.1) (KLOS.Descent.specExt k K))
      (pullback.snd (KLOS.Neron.Spec.fibreStructure π u.1) (KLOS.Descent.specExt k K))
      (KLOS.Neron.Spec.fibreStructure π u.1) (KLOS.Descent.specExt k K) :=
    IsPullback.of_hasPullback _ _
  have Pc := (Z.flip.paste_vert Y.flip).flip
  refine IsPullback.of_right (h₁₂ := pullback.fst (π ≫ p) (KLOS.Descent.specExt k K))
    (h₂₂ := pullback.fst p (KLOS.Descent.specExt k K)) ?_ ?_ (isPullback_toUK p π)
  · rw [fibreKι_fst, ratPtK_fst_fm]
    exact Pc
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, toUK_fst_fm, ratPtK_fst_fm, fibreKι_fst_assoc]
      have h1 : KLOS.Neron.fibreι π u.1 ≫ π = KLOS.Neron.Spec.fibreStructure π u.1 ≫ u.1 :=
        pullback.condition
      rw [h1, ← Category.assoc, pullback.condition, Category.assoc]
    · rw [Category.assoc, Category.assoc, toUK_snd_fm, ratPtK_snd_fm, fibreKι_snd, Category.comp_id]

end

section Epi

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

/-- `Spec K ⟶ Spec k` is an epimorphism of schemes for a field extension `K / k`. -/
theorem specExt_cancel {X : Scheme.{u}} (a b : Spec (.of k) ⟶ X)
    (h : KLOS.Descent.specExt k K ≫ a = KLOS.Descent.specExt k K ≫ b) : a = b := by
  have key : ∀ c : Spec (.of k) ⟶ X, ∃ (x : X) (fc : X.residueField x ⟶ .of k),
      c = Spec.map fc ≫ X.fromSpecResidueField x := fun c =>
    ⟨_, (Scheme.SpecToEquivOfField k X c).2, ((Scheme.SpecToEquivOfField k X).left_inv c).symm⟩
  obtain ⟨x, fa, rfl⟩ := key a
  obtain ⟨y, fb, rfl⟩ := key b
  have h2 := congrArg (Scheme.SpecToEquivOfField K X) h
  have e1 : ∀ (z : X) (g : X.residueField z ⟶ .of k),
      Scheme.SpecToEquivOfField K X (KLOS.Descent.specExt k K ≫ Spec.map g ≫ X.fromSpecResidueField z)
        = ⟨z, g ≫ CommRingCat.ofHom (algebraMap k K)⟩ := by
    intro z g
    have : KLOS.Descent.specExt k K ≫ Spec.map g ≫ X.fromSpecResidueField z =
        Spec.map (g ≫ CommRingCat.ofHom (algebraMap k K)) ≫ X.fromSpecResidueField z := by
      simp [KLOS.Descent.specExt]
    rw [this]
    exact (Scheme.SpecToEquivOfField K X).right_inv ⟨z, g ≫ CommRingCat.ofHom (algebraMap k K)⟩
  rw [e1, e1] at h2
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj h2
  have h4 := eq_of_heq h3
  have hm : Mono (CommRingCat.ofHom (algebraMap k K)) :=
    ConcreteCategory.mono_of_injective _ (algebraMap k K).injective
  rw [cancel_mono] at h4
  rw [h4]

end Epi

section Restrict

variable {X B P Q : Scheme.{u}}

/-- Restricting a pullback square over an open subscheme of the base. -/
theorem exists_isPullback_restrict (f : X ⟶ B) (U : B.Opens) (a : P ⟶ X) (b : P ⟶ Q)
    (q : Q ⟶ U.toScheme) (h : IsPullback a b f (q ≫ U.ι)) :
    ∃ a' : P ⟶ (f ⁻¹ᵁ U).toScheme, a' ≫ (f ⁻¹ᵁ U).ι = a ∧ IsPullback a' b (f ∣_ U) q := by
  have O := isPullback_morphismRestrict f U
  let a' : P ⟶ (f ⁻¹ᵁ U).toScheme := O.lift (b ≫ q) a (by simpa using h.w.symm)
  have ha' : a' ≫ (f ⁻¹ᵁ U).ι = a := O.lift_snd _ _ _
  have hb' : a' ≫ (f ∣_ U) = b ≫ q := O.lift_fst _ _ _
  refine ⟨a', ha', ?_⟩
  refine (IsPullback.of_bot (h₁₁ := b) (v₁₁ := a') (v₁₂ := q) (h₂₁ := f ∣_ U)
    (v₂₁ := (f ⁻¹ᵁ U).ι) (v₂₂ := U.ι) (h₃₁ := f) ?_ hb'.symm O).flip
  rw [ha']
  exact h.flip

end Restrict

section Main

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  (L : S.Modules) [SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L]
  (s₀ s₁ : Γ(L, ⊤)) {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K} {J : Type} [Fintype J]
  {B : J → CodimOne S}

attribute [local instance] KModel.instField KModel.instAlg

theorem ratPtK_eq_linePt (M : KModel L s₀ s₁ gS r p V G J B) (u : RatPt (M.j ≫ P1.toSpec M.k))
    (t : K) (ht : (ratPtK u ≫ M.eU.hom ≫ M.Uo.ι).appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
      algebraMapΓ (𝟙 (Spec (.of K))) t) :
    ratPtK u ≫ M.eU.hom ≫ M.Uo.ι = linePt t := by
  apply AffineSpace.hom_ext
  · rw [linePt_base, Category.assoc, Category.assoc, M.eU_over, ratPtK_snd_fm]
  · intro i
    cases i
    rw [ht, linePt_coord]

theorem exists_fibre_iso (M : KModel L s₀ s₁ gS r p V G J B) (u : RatPt (M.j ≫ P1.toSpec M.k))
    (t : K) (ht : (ratPtK u ≫ M.eU.hom ≫ M.Uo.ι).appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) =
      algebraMapΓ (𝟙 (Spec (.of K))) t) :
    ∃ ε : pencilMember L s₀ s₁ t gS ≅ KLOS.Descent.fibreK M.π u.1 K,
      ε.hom ≫ KLOS.Descent.fibreKι (M.j ≫ P1.toSpec M.k) M.π u.1 u.2 K ≫ M.e.hom ≫
        (graphToLine L s₀ s₁ gS ⁻¹ᵁ M.Uo).ι = pencilToGraph gS t L s₀ s₁ := by
  have hq := ratPtK_eq_linePt L s₀ s₁ M u t ht
  have Q1 := isPullback_pencil_line gS t L s₀ s₁
  obtain ⟨Zf', hZf', R⟩ := exists_isPullback_restrict (graphToLine L s₀ s₁ gS) M.Uo
    (pencilToGraph gS t L s₀ s₁) _ (ratPtK u ≫ M.eU.hom) (by rw [Category.assoc, hq]; exact Q1)
  have Pa := isPullback_fibreKι (K := K) (M.j ≫ P1.toSpec M.k) M.π u
  have hcompat : M.e.hom ≫ (graphToLine L s₀ s₁ gS ∣_ M.Uo) =
      toUK (M.j ≫ P1.toSpec M.k) M.π K ≫ M.eU.hom := by
    rw [← cancel_mono M.Uo.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc]
    exact M.e_compat
  have Pa2 : IsPullback (KLOS.Descent.fibreKι (M.j ≫ P1.toSpec M.k) M.π u.1 u.2 K ≫ M.e.hom)
      (pullback.snd (KLOS.Neron.Spec.fibreStructure M.π u.1) (KLOS.Descent.specExt M.k K))
      (graphToLine L s₀ s₁ gS ∣_ M.Uo) (ratPtK u ≫ M.eU.hom) :=
    Pa.of_iso (Iso.refl _) M.e (Iso.refl _) M.eU (by simp) (by simp) hcompat.symm (by simp)
  refine ⟨R.isoIsPullback _ _ Pa2, ?_⟩
  have h := R.isoIsPullback_hom_fst _ _ Pa2
  rw [← hZf']
  have h2 := congrArg (fun f => f ≫ (graphToLine L s₀ s₁ gS ⁻¹ᵁ M.Uo).ι) h
  simpa only [Category.assoc] using h2

end Main

end KLOS.Lsim

end
