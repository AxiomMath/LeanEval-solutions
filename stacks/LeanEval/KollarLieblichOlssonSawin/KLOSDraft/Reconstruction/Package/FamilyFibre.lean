module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyUniversal
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UpperSemicontinuity

set_option maxSynthPendingDepth 3

/-!
# The fibre of the universal family at a rational point

If `j : Spec κ ⟶ T` is a section of `h : T ⟶ Spec κ`, the fibre of `Z(Σ q^♯ aᵢ • p^* bᵢ) ⊂ X ×_κ T`
over `j` is `Z(Σ cᵢ bᵢ) ⊂ X` where `cᵢ = j^♯ aᵢ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

variable {X : Scheme.{u}} {κ : Type u} [Field κ] {g : X ⟶ Spec (.of κ)} {M : X.Modules}
  [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]

theorem exists_isPullback_zeroScheme {n : ℕ} (b : Fin n → Γ(M, ⊤)) {T : Scheme.{u}}
    (h : T ⟶ Spec (.of κ)) (a : Fin n → Γ(T, ⊤)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _)
    (c : Fin n → κ) (hc : ∀ i, j.appTop (a i) = (Scheme.ΓSpecIso (.of κ)).inv (c i)) :
    ∃ u : (zeroScheme X M (∑ i, algOf g (c i) • b i)).subscheme ⟶
        (zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
          (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subscheme,
      IsPullback ((zeroScheme X M (∑ i, algOf g (c i) • b i)).subschemeι ≫ g) u j
        ((zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
          (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subschemeι ≫
          pullback.snd g h) := by
  set p := pullback.fst g h with hp
  set q := pullback.snd g h with hq
  set Zu := zeroScheme (pullback g h) ((Scheme.Modules.pullback p).obj M)
    (secOf M p b (fun i => q.appTop (a i))) with hZu
  set Z0 := zeroScheme X M (∑ i, algOf g (c i) • b i) with hZ0
  have hcond : g ≫ j ≫ h = g := by rw [hj]; simp
  let v : X ⟶ pullback g h := pullback.lift (𝟙 X) (g ≫ j) (by simpa using hcond.symm)
  have hvp : v ≫ p = 𝟙 X := pullback.lift_fst _ _ _
  have hvq : v ≫ q = g ≫ j := pullback.lift_snd _ _ _
  have hpb : IsPullback p q g h := IsPullback.of_hasPullback g h
  have hB : IsPullback v g q j := by
    refine IsPullback.of_right (h₁₂ := p) (v₁₃ := g) (h₂₂ := h) ?_ hvq hpb
    rw [hvp, hj]
    exact IsPullback.id_horiz g
  have hZ : Zu.comap v = Z0 := by
    rw [hZu, zeroScheme_comap_secOf' M p v (𝟙 X) hvp b (fun i => q.appTop (a i)), hZ0]
    have hcoef : ∀ i, v.appTop (q.appTop (a i)) = algOf g (c i) := by
      intro i
      have e1 : v.appTop (q.appTop (a i)) = (v ≫ q).appTop (a i) := rfl
      rw [e1, hvq]
      show g.appTop (j.appTop (a i)) = _
      rw [hc]
      rfl
    simp only [hcoef]
    exact zeroScheme_secOf_id M b _
  rw [← hZ]
  have hA : IsPullback (Zu.comap v).subschemeι ((Zu.comapIso v).hom ≫ pullback.snd v Zu.subschemeι)
      v Zu.subschemeι := by
    refine IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ (Zu.comapIso v) ?_ ?_
    · simp
    · simp
  exact ⟨_, hA.paste_horiz hB.flip⟩

/-- Geometric reducedness is invariant under isomorphism of the source and of the base. -/
theorem geometricallyReduced_iff_of_iso {A B C D : Scheme.{u}} (e₁ : A ≅ B) (e₂ : C ≅ D)
    (f : A ⟶ C) (f' : B ⟶ D) (h : e₁.hom ≫ f' = f ≫ e₂.hom) :
    GeometricallyReduced f' ↔ GeometricallyReduced f := by
  have : (geometrically IsReduced).RespectsIso := inferInstance
  constructor
  · intro hf'
    have h1 : geometrically IsReduced f' := hf'.1
    have h2 : geometrically IsReduced (e₁.hom ≫ f') := (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 h1
    rw [h] at h2
    exact ⟨(MorphismProperty.cancel_right_of_respectsIso _ _ _).1 h2⟩
  · intro hf
    have h1 : geometrically IsReduced f := hf.1
    have h2 : geometrically IsReduced (f ≫ e₂.hom) := (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 h1
    rw [← h] at h2
    exact ⟨(MorphismProperty.cancel_left_of_respectsIso _ _ _).1 h2⟩

/-- The fibre of the universal family over a rational point `t` (with `κ(t) ≅ κ`) is geometrically
reduced iff the corresponding `Z(Σ cᵢ bᵢ) ⊂ X` is. -/
theorem exists_iso_fiber {n : ℕ} (b : Fin n → Γ(M, ⊤)) {T : Scheme.{u}}
    (h : T ⟶ Spec (.of κ)) (a : Fin n → Γ(T, ⊤)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _)
    (c : Fin n → κ) (hc : ∀ i, j.appTop (a i) = (Scheme.ΓSpecIso (.of κ)).inv (c i))
    (t : T) (e : Spec (.of κ) ≅ Spec (T.residueField t)) (he : e.hom ≫ T.fromSpecResidueField t = j) :
    ∃ φ : (zeroScheme X M (∑ i, algOf g (c i) • b i)).subscheme ≅
        ((zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
          (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subschemeι ≫
          pullback.snd g h).fiber t,
      φ.hom ≫ ((zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
          (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subschemeι ≫
          pullback.snd g h).fiberToSpecResidueField t =
        ((zeroScheme X M (∑ i, algOf g (c i) • b i)).subschemeι ≫ g) ≫ e.hom := by
  obtain ⟨u, hpb⟩ := exists_isPullback_zeroScheme (g := g) b h a j hj c hc
  have hE : IsPullback e.hom j (T.fromSpecResidueField t) (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by simp [he]⟩
  have hpb' := hpb.paste_horiz hE
  rw [Category.comp_id] at hpb'
  exact ⟨hpb'.flip.isoPullback, hpb'.flip.isoPullback_hom_snd⟩

theorem geometricallyReduced_fiber_iff {n : ℕ} (b : Fin n → Γ(M, ⊤)) {T : Scheme.{u}}
    (h : T ⟶ Spec (.of κ)) (a : Fin n → Γ(T, ⊤)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _)
    (c : Fin n → κ) (hc : ∀ i, j.appTop (a i) = (Scheme.ΓSpecIso (.of κ)).inv (c i))
    (t : T) (e : Spec (.of κ) ≅ Spec (T.residueField t)) (he : e.hom ≫ T.fromSpecResidueField t = j) :
    GeometricallyReduced (((zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
          (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subschemeι ≫
          pullback.snd g h).fiberToSpecResidueField t) ↔
      GeometricallyReduced ((zeroScheme X M (∑ i, algOf g (c i) • b i)).subschemeι ≫ g) := by
  obtain ⟨φ, hφ⟩ := exists_iso_fiber (g := g) b h a j hj c hc t e he
  exact geometricallyReduced_iff_of_iso φ e _ _ hφ

theorem fiberDimension_eq {n : ℕ} (b : Fin n → Γ(M, ⊤)) {T : Scheme.{u}}
    (h : T ⟶ Spec (.of κ)) (a : Fin n → Γ(T, ⊤)) (j : Spec (.of κ) ⟶ T) (hj : j ≫ h = 𝟙 _)
    (c : Fin n → κ) (hc : ∀ i, j.appTop (a i) = (Scheme.ΓSpecIso (.of κ)).inv (c i))
    (t : T) (e : Spec (.of κ) ≅ Spec (T.residueField t)) (he : e.hom ≫ T.fromSpecResidueField t = j) :
    Scheme.Hom.fiberDimension ((zeroScheme (pullback g h) ((Scheme.Modules.pullback (pullback.fst g h)).obj M)
          (secOf M (pullback.fst g h) b (fun i => (pullback.snd g h).appTop (a i)))).subschemeι ≫
          pullback.snd g h) t =
      topologicalKrullDim (zeroScheme X M (∑ i, algOf g (c i) • b i)).subscheme := by
  obtain ⟨φ, -⟩ := exists_iso_fiber (g := g) b h a j hj c hc t e he
  exact (φ.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm

end KLOS.Family

end
