module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyIso

set_option maxSynthPendingDepth 3

/-!
# The pair family `D = Z(s_f)`, `B = Z(s_f) ∩ Z(s_g)` over a base `T`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ] (g : X ⟶ Spec (.of κ)) (M : X.Modules)
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] {n : ℕ} (b : Fin n → Γ(M, ⊤))
  {T : Scheme.{u}} (h : T ⟶ Spec (.of κ))

/-- The universal zero scheme `Z(Σ q^♯ aᵢ • p^* bᵢ) ⊂ X ×_κ T`. -/
def fam (a : Fin n → Γ(T, ⊤)) : (pullback g h).IdealSheafData :=
  zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
    (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))

/-- `D = Z(s_f)` and its structure map to `T`. -/
abbrev famD (a : Fin n → Γ(T, ⊤)) : Scheme.{u} := (fam g M b h a).subscheme

abbrev famπD (a : Fin n → Γ(T, ⊤)) : famD g M b h a ⟶ T :=
  (fam g M b h a).subschemeι ≫ pullback.snd g h

/-- `B = Z(s_f) ∩ Z(s_g)` and its structure map to `T`. -/
abbrev famB (af ag : Fin n → Γ(T, ⊤)) : Scheme.{u} :=
  pullback (fam g M b h af).subschemeι (fam g M b h ag).subschemeι

abbrev famπB (af ag : Fin n → Γ(T, ⊤)) : famB g M b h af ag ⟶ T :=
  pullback.fst _ _ ≫ famπD g M b h af

variable {g M b h}

theorem exists_isPullback_of_comap {Y Y' : Scheme.{u}} (v : Y' ⟶ Y) (I : Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (hI : I.comap v = I') :
    ∃ u : I'.subscheme ⟶ I.subscheme, IsPullback I'.subschemeι u v I.subschemeι := by
  subst hI
  refine ⟨(I.comapIso v).hom ≫ pullback.snd v I.subschemeι, ?_⟩
  refine IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ (I.comapIso v) ?_ ?_
  · simp
  · simp

/-- The base change of the pair family along `ψ : T' ⟶ T` is the pair family over `T'`. -/
theorem exists_isPullback_baseChange {T' : Scheme.{u}} (ψ : T' ⟶ T) (af ag : Fin n → Γ(T, ⊤)) :
    ∃ (uD : famD g M b (ψ ≫ h) (fun i => ψ.appTop (af i)) ⟶ famD g M b h af)
      (uB : famB g M b (ψ ≫ h) (fun i => ψ.appTop (af i)) (fun i => ψ.appTop (ag i)) ⟶
        famB g M b h af ag),
      IsPullback uD (famπD g M b (ψ ≫ h) (fun i => ψ.appTop (af i))) (famπD g M b h af) ψ ∧
      IsPullback uB (famπB g M b (ψ ≫ h) (fun i => ψ.appTop (af i)) (fun i => ψ.appTop (ag i)))
        (famπB g M b h af ag) ψ := by
  set p := pullback.fst g h with hp
  set q := pullback.snd g h with hq
  set p' := pullback.fst g (ψ ≫ h) with hp'
  set q' := pullback.snd g (ψ ≫ h) with hq'
  let v : pullback g (ψ ≫ h) ⟶ pullback g h :=
    pullback.lift p' (q' ≫ ψ) (by rw [Category.assoc]; exact pullback.condition)
  have hvp : v ≫ p = p' := pullback.lift_fst _ _ _
  have hvq : v ≫ q = q' ≫ ψ := pullback.lift_snd _ _ _
  have hv : IsPullback v q' q ψ := by
    refine IsPullback.of_right (h₁₂ := p) (v₁₃ := g) (h₂₂ := h) ?_ hvq
      (IsPullback.of_hasPullback g h)
    rw [hvp]
    exact IsPullback.of_hasPullback g (ψ ≫ h)
  have hcomap : ∀ a : Fin n → Γ(T, ⊤), (fam g M b h a).comap v =
      fam g M b (ψ ≫ h) (fun i => ψ.appTop (a i)) := by
    intro a
    have hc : ∀ i, v.appTop (q.appTop (a i)) = q'.appTop (ψ.appTop (a i)) := fun i => by
      have e1 : v.appTop (q.appTop (a i)) = (v ≫ q).appTop (a i) := rfl
      rw [e1, hvq]
      rfl
    unfold fam
    rw [zeroScheme_comap_secOf' M p v p' hvp b (fun i => q.appTop (a i))]
    simp only [hc]
    rfl
  obtain ⟨uf, hf⟩ := exists_isPullback_of_comap v _ _ (hcomap af)
  obtain ⟨ug, hg⟩ := exists_isPullback_of_comap v _ _ (hcomap ag)
  have hD : ∀ {I : (pullback g h).IdealSheafData} {I' : (pullback g (ψ ≫ h)).IdealSheafData}
      {u : I'.subscheme ⟶ I.subscheme}, IsPullback I'.subschemeι u v I.subschemeι →
      IsPullback u (I'.subschemeι ≫ q') (I.subschemeι ≫ q) ψ := fun hI => hI.flip.paste_vert hv
  refine ⟨uf, pullback.lift (pullback.fst _ _ ≫ uf) (pullback.snd _ _ ≫ ug) ?_,
    hD hf, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hf.w, ← hg.w, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · have := (isPullback_pullback_map hf.flip hg.flip).paste_vert hv
    simpa [famπB, famπD, Category.assoc] using this
/-- The section `X ⟶ X ×_κ T` induced by a rational point `j` of `T`. -/
def ratV (g : X ⟶ Spec (.of κ)) (h : T ⟶ Spec (.of κ)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _) :
    X ⟶ pullback g h :=
  pullback.lift (𝟙 X) (g ≫ j) (by rw [Category.id_comp, Category.assoc, hj, Category.comp_id])

theorem ratV_fst (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _) : ratV g h j hj ≫ pullback.fst g h = 𝟙 X :=
  pullback.lift_fst _ _ _

theorem ratV_snd (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _) :
    ratV g h j hj ≫ pullback.snd g h = g ≫ j :=
  pullback.lift_snd _ _ _

theorem isPullback_ratV (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _) :
    IsPullback (ratV g h j hj) g (pullback.snd g h) j := by
  refine IsPullback.of_right (h₁₂ := pullback.fst g h) (v₁₃ := g) (h₂₂ := h) ?_ (ratV_snd j hj)
    (IsPullback.of_hasPullback g h)
  rw [ratV_fst, hj]
  exact IsPullback.id_horiz g

theorem comap_ratV (a : Fin n → Γ(T, ⊤)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _)
    (c : Fin n → κ) (hc : ∀ i, j.appTop (a i) = (Scheme.ΓSpecIso (.of κ)).inv (c i)) :
    (fam g M b h a).comap (ratV g h j hj) = zeroScheme X M (∑ i, algOf g (c i) • b i) := by
  have hcoef : ∀ i, (ratV g h j hj).appTop ((pullback.snd g h).appTop (a i)) = algOf g (c i) := by
    intro i
    have e1 : (ratV g h j hj).appTop ((pullback.snd g h).appTop (a i)) =
        (ratV g h j hj ≫ pullback.snd g h).appTop (a i) := rfl
    rw [e1, ratV_snd]
    show g.appTop (j.appTop (a i)) = _
    rw [hc]
    rfl
  unfold fam
  rw [zeroScheme_comap_secOf' M (pullback.fst g h) (ratV g h j hj) (𝟙 X) (ratV_fst j hj) b]
  simp only [hcoef]
  exact zeroScheme_secOf_id M b _

/-- Pulling back a pullback along a rational point and an isomorphism of the point with the
residue field gives a fibre. -/
theorem exists_iso_fiber_of_isPullback {P B : Scheme.{u}} (u : P ⟶ B) (σ : P ⟶ Spec (.of κ))
    (π : B ⟶ T) (j : Spec (.of κ) ⟶ T) (hpb : IsPullback u σ π j) (t : T)
    (e : Spec (.of κ) ≅ Spec (T.residueField t)) (he : e.hom ≫ T.fromSpecResidueField t = j) :
    ∃ φ : P ≅ π.fiber t, φ.hom ≫ π.fiberToSpecResidueField t = σ ≫ e.hom := by
  have hE : IsPullback e.hom j (T.fromSpecResidueField t) (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by simp [he]⟩
  have hpb' := hpb.flip.paste_horiz hE
  rw [Category.comp_id] at hpb'
  exact ⟨hpb'.flip.isoPullback, hpb'.flip.isoPullback_hom_snd⟩

theorem exists_iso_fiberB (af ag : Fin n → Γ(T, ⊤)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _)
    (cf cg : Fin n → κ) (hcf : ∀ i, j.appTop (af i) = (Scheme.ΓSpecIso (.of κ)).inv (cf i))
    (hcg : ∀ i, j.appTop (ag i) = (Scheme.ΓSpecIso (.of κ)).inv (cg i))
    (t : T) (e : Spec (.of κ) ≅ Spec (T.residueField t)) (he : e.hom ≫ T.fromSpecResidueField t = j) :
    ∃ φ : pullback (zeroScheme X M (∑ i, algOf g (cf i) • b i)).subschemeι
        (zeroScheme X M (∑ i, algOf g (cg i) • b i)).subschemeι ≅
        (famπB g M b h af ag).fiber t,
      φ.hom ≫ (famπB g M b h af ag).fiberToSpecResidueField t =
        (pullback.fst _ _ ≫ (zeroScheme X M (∑ i, algOf g (cf i) • b i)).subschemeι ≫ g) ≫ e.hom := by
  obtain ⟨uf, hf⟩ := exists_isPullback_of_comap (ratV g h j hj) _ _ (comap_ratV (M := M) (b := b) af j hj cf hcf)
  obtain ⟨ug, hg⟩ := exists_isPullback_of_comap (ratV g h j hj) _ _ (comap_ratV (M := M) (b := b) ag j hj cg hcg)
  have h1 := (isPullback_pullback_map hf.flip hg.flip).paste_vert (isPullback_ratV j hj)
  rw [Category.assoc, Category.assoc] at h1
  obtain ⟨φ, hφ⟩ := exists_iso_fiber_of_isPullback _ _ (famπB g M b h af ag) j h1 t e he
  exact ⟨φ, by simpa [Category.assoc] using hφ⟩

theorem exists_iso_fiber_transfer {A B T' T'' : Scheme.{u}} (a : A ⟶ B)
    (π' : A ⟶ T') (π : B ⟶ T'') (ψ : T' ⟶ T'') [IsOpenImmersion ψ] (hpb : IsPullback a π' π ψ)
    (t : T') :
    ∃ φ : π'.fiber t ≅ π.fiber (ψ t),
      φ.hom ≫ π.fiberToSpecResidueField (ψ t) =
        π'.fiberToSpecResidueField t ≫ Spec.map (ψ.residueFieldMap t) := by
  obtain ⟨m, h⟩ : ∃ m, IsPullback m (π'.fiberToSpecResidueField t)
      (π.fiberToSpecResidueField (ψ t)) (Spec.map (ψ.residueFieldMap t)) :=
    ⟨_, isPullback_fiberToSpecResidueField_of_isPullback hpb t⟩
  haveI : IsIso (Spec.map (ψ.residueFieldMap t)) := inferInstance
  haveI : IsIso m := IsPullback.isIso_fst_of_isIso h
  exact ⟨asIso m, h.w⟩

theorem geometricallyReduced_fiber_transfer {A B T' T'' : Scheme.{u}} (a : A ⟶ B)
    (π' : A ⟶ T') (π : B ⟶ T'') (ψ : T' ⟶ T'') [IsOpenImmersion ψ] (hpb : IsPullback a π' π ψ)
    (t : T') :
    GeometricallyReduced (π'.fiberToSpecResidueField t) ↔
      GeometricallyReduced (π.fiberToSpecResidueField (ψ t)) := by
  obtain ⟨φ, hφ⟩ := exists_iso_fiber_transfer a π' π ψ hpb t
  exact (geometricallyReduced_iff_of_iso φ (asIso (Spec.map (ψ.residueFieldMap t))) _ _ hφ).symm

theorem fiberDimension_transfer {A B T' T'' : Scheme.{u}} (a : A ⟶ B)
    (π' : A ⟶ T') (π : B ⟶ T'') (ψ : T' ⟶ T'') [IsOpenImmersion ψ] (hpb : IsPullback a π' π ψ)
    (t : T') :
    Scheme.Hom.fiberDimension π' t = Scheme.Hom.fiberDimension π (ψ t) := by
  obtain ⟨φ, -⟩ := exists_iso_fiber_transfer a π' π ψ hpb t
  exact φ.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq

end KLOS.Family

end
