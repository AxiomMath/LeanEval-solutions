module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aZ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aSpread

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: triviality of a pullback spreads to a stage (generic limit statement)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
  Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

variable {I : Type u} [Category.{u} I] [IsCofiltered I]

theorem exists_stage_pullback_iso_unit (hthin : ∀ {a b : I} (f g : a ⟶ b), f = g)
    (D : I ⥤ Scheme.{u}) [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I) (L : (D.obj i₀).Modules)
    [IsInvertible (D.obj i₀).presheaf (structureSheafRing (D.obj i₀).toRingedSpace).property L]
    (e : Nonempty ((Scheme.Modules.pullback (c.π.app i₀)).obj L ≅
      SheafOfModules.unit (structureSheafRing c.pt.toRingedSpace))) :
    ∃ (j : I) (f : j ⟶ i₀), Nonempty ((Scheme.Modules.pullback (D.map f)).obj L ≅
      SheafOfModules.unit (structureSheafRing (D.obj j).toRingedSpace)) := by
  classical
  obtain ⟨ι, hfin, V, a, hVaff, hcov, hbij⟩ :=
    exists_finite_affine_trivialising_cover (D.obj i₀) L
  have ha : ∀ i, Function.Bijective fun c : Γ(D.obj i₀, V i) => c • a i := fun i => by
    have h := hbij i (V i) le_rfl
    have e : L.val.map (homOfLE (le_refl (V i))).op (a i) = a i := by
      rw [show (homOfLE (le_refl (V i))).op = 𝟙 _ from Subsingleton.elim _ _]
      simp
      rfl
    rw [← e]
    exact h
  have hcc : ∀ i j, ∃ w : Γ(D.obj i₀, V i ⊓ V j),
      L.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) =
      w • L.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j) := by
    intro i j
    obtain ⟨w, hw⟩ := Stacks.SheafOfModules.exists_units_smul_eq (X := (D.obj i₀).toRingedSpace)
      L (V i ⊓ V j) _ _ (hbij j _ inf_le_right) (hbij i _ inf_le_left)
    exact ⟨w, hw.symm⟩
  choose cc hcc using hcc
  haveI := isAffineHom_π_app D c hc i₀
  obtain ⟨u, v, huv, hu⟩ := exists_local_units_of_iso_unit_pullback (c.π.app i₀) L e V hVaff
    (fun i => (hVaff i).preimage _) a ha cc hcc
  -- spread the units
  obtain ⟨T, h, y, hy⟩ := exists_stage_finite D c hc hthin i₀ (Sum.elim V V)
    (fun k => by rcases k with k | k <;> exact hVaff k)
    (fun k => Sum.rec (motive := fun k => Γ(c.pt, c.π.app i₀ ⁻¹ᵁ Sum.elim V V k)) u v k)
  let u' : ∀ i, Γ(D.obj T, D.map h ⁻¹ᵁ V i) := fun i => y (Sum.inl i)
  let v' : ∀ i, Γ(D.obj T, D.map h ⁻¹ᵁ V i) := fun i => y (Sum.inr i)
  have hyu : ∀ i, (c.π.app T).appLE (D.map h ⁻¹ᵁ V i) (c.π.app i₀ ⁻¹ᵁ V i)
      (cone_preimage_eq D c h (V i)).ge (u' i) = u i := fun i => hy (Sum.inl i)
  have hyv : ∀ i, (c.π.app T).appLE (D.map h ⁻¹ᵁ V i) (c.π.app i₀ ⁻¹ᵁ V i)
      (cone_preimage_eq D c h (V i)).ge (v' i) = v i := fun i => hy (Sum.inr i)
  have hid : ∀ (A B : (D.obj i₀).Opens), D.map h ⁻¹ᵁ (A ⊓ B) = D.map h ⁻¹ᵁ A ⊓ D.map h ⁻¹ᵁ B :=
    fun A B => rfl
  -- spread the identities
  let ru : ∀ i j : ι, Γ(D.obj T, D.map h ⁻¹ᵁ (V i ⊓ V j)) := fun i j =>
    (D.obj T).presheaf.map (homOfLE (Scheme.Hom.preimage_mono (D.map h)
      (inf_le_left : V i ⊓ V j ≤ V i))).op (u' i)
  let rv : ∀ i j : ι, Γ(D.obj T, D.map h ⁻¹ᵁ (V i ⊓ V j)) := fun i j =>
    (D.obj T).presheaf.map (homOfLE (Scheme.Hom.preimage_mono (D.map h)
      (inf_le_right : V i ⊓ V j ≤ V j))).op (u' j)
  obtain ⟨T', g, hg⟩ := exists_stage_eq_finite D c hc hthin i₀
    (Sum.elim V (fun p : ι × ι => V p.1 ⊓ V p.2)) T h
    (fun k => by
      rcases k with i | p
      · exact ((hVaff i).preimage (D.map h)).isCompact
      · exact (((hVaff p.1).preimage (D.map h)).isCompact.inter_of_isOpen
          ((hVaff p.2).preimage (D.map h)).isCompact (D.map h ⁻¹ᵁ V p.1).2
          (D.map h ⁻¹ᵁ V p.2).2))
    (fun k => Sum.rec (motive := fun k => Γ(D.obj T, D.map h ⁻¹ᵁ
        Sum.elim V (fun p : ι × ι => V p.1 ⊓ V p.2) k))
      (fun i => u' i * v' i)
      (fun p => ru p.1 p.2 * (D.map h).appLE (V p.1 ⊓ V p.2) _ le_rfl (cc p.1 p.2)) k)
    (fun k => Sum.rec (motive := fun k => Γ(D.obj T, D.map h ⁻¹ᵁ
        Sum.elim V (fun p : ι × ι => V p.1 ⊓ V p.2) k))
      (fun i => 1) (fun p => rv p.1 p.2) k)
    (fun k => by
      rcases k with i | p
      · show (c.π.app T).appLE (D.map h ⁻¹ᵁ V i) (c.π.app i₀ ⁻¹ᵁ V i) _ (u' i * v' i) =
          (c.π.app T).appLE (D.map h ⁻¹ᵁ V i) (c.π.app i₀ ⁻¹ᵁ V i) _ 1
        rw [map_mul, map_one, hyu, hyv, huv]
      · obtain ⟨i, j⟩ := p
        have hA : ∀ (i j : ι) (k : ι) (hk : V i ⊓ V j ≤ V k),
            (c.π.app T).appLE (D.map h ⁻¹ᵁ (V i ⊓ V j)) (c.π.app i₀ ⁻¹ᵁ (V i ⊓ V j))
              (cone_preimage_eq D c h _).ge
              ((D.obj T).presheaf.map (homOfLE (Scheme.Hom.preimage_mono (D.map h) hk)).op
                (y (Sum.inl k) : Γ(D.obj T, D.map h ⁻¹ᵁ V k))) =
            c.pt.presheaf.map (homOfLE (Scheme.Hom.preimage_mono (c.π.app i₀) hk)).op
              (u k) := by
          intro i j k hk
          rw [← hyu k]
          exact appLE_res_res (c.π.app T) (Scheme.Hom.preimage_mono (D.map h) hk)
            (Scheme.Hom.preimage_mono (c.π.app i₀) hk) _ _ _
        have hB : ∀ (A : (D.obj i₀).Opens) (x : Γ(D.obj i₀, A)),
            (c.π.app T).appLE (D.map h ⁻¹ᵁ A) (c.π.app i₀ ⁻¹ᵁ A) (cone_preimage_eq D c h A).ge
              ((D.map h).appLE A (D.map h ⁻¹ᵁ A) le_rfl x) =
            (c.π.app i₀).appLE A (c.π.app i₀ ⁻¹ᵁ A) le_rfl x := by
          intro A x
          rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
          simp only [Cone.w]
        show (c.π.app T).appLE (D.map h ⁻¹ᵁ (V i ⊓ V j)) (c.π.app i₀ ⁻¹ᵁ (V i ⊓ V j)) _
            (ru i j * (D.map h).appLE (V i ⊓ V j) _ le_rfl (cc i j)) =
          (c.π.app T).appLE (D.map h ⁻¹ᵁ (V i ⊓ V j)) (c.π.app i₀ ⁻¹ᵁ (V i ⊓ V j)) _ (rv i j)
        rw [map_mul, hB]
        exact (congrArg₂ (· * ·) (hA i j i inf_le_left) rfl).trans
          ((hu i j).trans (hA i j j inf_le_right).symm))
  refine ⟨T', g ≫ h, nonempty_iso_unit_pullback_of_local_units (D.map (g ≫ h)) L V hVaff hcov
    a ha cc hcc (fun i => (stageMap D g h (g ≫ h) rfl (V i)).hom (u' i))
    (fun i => (stageMap D g h (g ≫ h) rfl (V i)).hom (v' i)) (fun i => ?_) (fun i j => ?_)⟩
  · have := hg (Sum.inl i)
    change (stageMap D g h (g ≫ h) rfl (V i)).hom (u' i * v' i) =
      (stageMap D g h (g ≫ h) rfl (V i)).hom 1 at this
    rwa [map_mul, map_one] at this
  · have := hg (Sum.inr (i, j))
    change (stageMap D g h (g ≫ h) rfl (V i ⊓ V j)).hom (ru i j * (D.map h).appLE (V i ⊓ V j) _
        le_rfl (cc i j)) = (stageMap D g h (g ≫ h) rfl (V i ⊓ V j)).hom (rv i j) at this
    rw [map_mul, stageMap_appLE] at this
    have e1 := stageMap_res D g h (g ≫ h) rfl (inf_le_left : V i ⊓ V j ≤ V i) (u' i)
    have e2 := stageMap_res D g h (g ≫ h) rfl (inf_le_right : V i ⊓ V j ≤ V j) (u' j)
    refine Eq.trans ?_ (this.trans e2)
    exact congrArg (fun x => x * (D.map (g ≫ h)).appLE (V i ⊓ V j)
      (D.map (g ≫ h) ⁻¹ᵁ (V i ⊓ V j)) le_rfl (cc i j)) e1.symm


end KLOS.Descent.Glue

end
