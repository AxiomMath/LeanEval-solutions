module

public import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.PushforwardEmbedding
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap

set_option maxSynthPendingDepth 3

/-!
# Stein property for a proper morphism to a normal noetherian integral scheme

`p : S ⟶ Y` proper dominant, `S`, `Y` integral, `Y` normal locally noetherian, and `K(Y)`
algebraically closed in `K(S)` give `p_* 𝒪_S = 𝒪_Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Descent.Lnt

variable {S Y : Scheme.{u}}

/-- `Γ(S, p⁻¹V)` is a finite `Γ(Y, V)`-module for `V` affine, `p` proper, `Y` loc. noetherian. -/
theorem moduleFinite_sections_of_isProper [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (p : S ⟶ Y) [IsProper p] (V : Y.Opens) (hV : IsAffineOpen V) :
    letI := (p.app V).hom.toAlgebra
    Module.Finite Γ(Y, V) Γ(S, p ⁻¹ᵁ V) := by
  letI := (p.app V).hom.toAlgebra
  haveI : (SheafOfModules.unit S.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  haveI hcoh := ProperCoherenceWitness.isCoherent_pushforward p (SheafOfModules.unit S.ringCatSheaf)
  have hqf : ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit S.ringCatSheaf)).IsQuasicoherent ∧ ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit S.ringCatSheaf)).IsFiniteType := ((Stacks.AlgebraicGeometry.CoherenceCriteria.coherent_tfae Y
    ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit S.ringCatSheaf))).out 1 2).mp
    (by assumption)
  obtain ⟨hq1, hq2⟩ := hqf
  haveI := hq1
  haveI := hq2
  have h := moduleFinite_sections_on_affine
    ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit S.ringCatSheaf)) V hV
  exact Module.Finite.equiv (LinearEquiv.ofBijective
    (Stacks.FiniteMorphismProjective.sectionsToRing p V) ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩)

section FunctionFieldCompat

variable [IsIntegral S] [IsIntegral Y] (p : S ⟶ Y) [IsDominant p]

instance nonempty_preimage_of_nonempty (V : Y.Opens) [Nonempty V] : Nonempty (p ⁻¹ᵁ V) := by
  obtain ⟨y, hy⟩ := (inferInstance : Nonempty V)
  obtain ⟨x, hx⟩ := (Scheme.Hom.denseRange p).exists_mem_open V.isOpen ⟨y, hy⟩
  exact ⟨⟨x, by simpa using hx⟩⟩

/-- Compatibility of the generic germs with `p`. -/
theorem ff_comm (V : Y.Opens) [Nonempty V] (a : Γ(Y, V)) :
    dominantFunctionFieldMap p ((Y.germToFunctionField V).hom a) =
      (S.germToFunctionField (p ⁻¹ᵁ V)).hom ((p.app V).hom a) := by
  obtain ⟨x, hx⟩ := (inferInstance : Nonempty (p ⁻¹ᵁ V))
  have := dominantFunctionFieldMap_germToFunctionField_of_mem p x V hx (p ⁻¹ᵁ V) hx le_rfl a
  simpa [Scheme.Hom.appLE] using this

theorem injective_app (V : Y.Opens) [Nonempty V] : Function.Injective (p.app V).hom := by
  intro a b hab
  apply Scheme.germToFunctionField_injective Y V
  apply (dominantFunctionFieldMap p).injective
  rw [ff_comm p V a, ff_comm p V b, hab]

theorem surjective_app_affine [IsLocallyNoetherian S] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsProper p]
    (halg : letI := (dominantFunctionFieldMap p).toAlgebra
      ∀ a : S.functionField, IsAlgebraic Y.functionField a →
        a ∈ Set.range (algebraMap Y.functionField S.functionField))
    (V : Y.Opens) (hV : IsAffineOpen V) [Nonempty V] : Function.Surjective (p.app V).hom := by
  letI : Algebra Γ(Y, V) Γ(S, p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(S, p ⁻¹ᵁ V) := moduleFinite_sections_of_isProper p V hV
  haveI : IsDomain Γ(Y, V) := IsIntegral.component_integral V
  haveI : IsIntegrallyClosed Γ(Y, V) :=
    (isNormal_iff_forall_affineOpen_normal Y).mp inferInstance ⟨V, hV⟩ inferInstance
  haveI := functionField_isFractionRing_of_isAffineOpen Y V hV
  intro b
  set e := (S.germToFunctionField (p ⁻¹ᵁ V)).hom b with he
  obtain ⟨q, hqm, hq⟩ := Algebra.IsIntegral.isIntegral (R := Γ(Y, V)) b
  have hq' : Polynomial.eval₂ ((dominantFunctionFieldMap p).comp (Y.germToFunctionField V).hom) e q
      = 0 := by
    have h1 := congrArg (S.germToFunctionField (p ⁻¹ᵁ V)).hom hq
    rw [Polynomial.hom_eval₂, map_zero] at h1
    rw [← h1]
    congr 1
    ext a
    exact ff_comm p V a
  letI := (dominantFunctionFieldMap p).toAlgebra
  have hal : IsAlgebraic Y.functionField e := by
    refine IsIntegral.isAlgebraic ⟨q.map (Y.germToFunctionField V).hom, hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hq'
  obtain ⟨f, hf⟩ := halg e hal
  have hfint : IsIntegral Γ(Y, V) f := by
    refine ⟨q, hqm, ?_⟩
    apply (dominantFunctionFieldMap p).injective
    rw [Polynomial.hom_eval₂, map_zero]
    rw [← hq']
    congr 1
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Γ(Y, V)) (K := Y.functionField)).mp hfint
  refine ⟨a, Scheme.germToFunctionField_injective S (p ⁻¹ᵁ V) ?_⟩
  rw [← ff_comm p V a, ← he, ← hf]
  exact congrArg _ ha

theorem app_res (W V : Y.Opens) (h : W ≤ V) (a : Γ(Y, V)) :
    (p.app W).hom (Y.presheaf.map (homOfLE h).op a) =
      S.presheaf.map ((Opens.map p.base).map (homOfLE h)).op ((p.app V).hom a) :=
  (ConcreteCategory.congr_hom (p.naturality (homOfLE h).op) a)

end FunctionFieldCompat

theorem bijective_app_of_algClosed' [IsIntegral S] [IsIntegral Y] [IsNormal Y]
    [IsLocallyNoetherian Y] (p : S ⟶ Y) [IsProper p] [IsDominant p]
    (halg : letI := (dominantFunctionFieldMap p).toAlgebra
      ∀ a : S.functionField, IsAlgebraic Y.functionField a →
        a ∈ Set.range (algebraMap Y.functionField S.functionField))
    (V : Y.Opens) : Function.Bijective (p.app V).hom := by
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  by_cases hV : Nonempty V
  · refine ⟨injective_app p V, ?_⟩
    intro s
    have hloc : ∀ y : V, ∃ W : Y.Opens, IsAffineOpen W ∧ (y : Y) ∈ W ∧ W ≤ V := fun y => by
      obtain ⟨W, hW, hyW, hWV⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := V)
        (x := (y : Y)) y.2
      exact ⟨W, hW, hyW, hWV⟩
    choose W hWaff hyW hWV using hloc
    have hne : ∀ y, Nonempty (W y) := fun y => ⟨⟨y, hyW y⟩⟩
    have hsurj : ∀ y, ∃ a : Γ(Y, W y), (p.app (W y)).hom a =
        S.presheaf.map ((Opens.map p.base).map (homOfLE (hWV y))).op s := fun y => by
      haveI := hne y
      exact surjective_app_affine p halg (W y) (hWaff y) _
    choose a ha using hsurj
    have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf W (fun y => a y) := by
      intro y z
      by_cases hn : ((W y ⊓ W z : Y.Opens) : Set Y).Nonempty
      · apply @injective_app S Y _ _ p _ (W y ⊓ W z) hn.to_subtype
        show (p.app (W y ⊓ W z)).hom (Y.presheaf.map (homOfLE inf_le_left).op (a y)) =
          (p.app (W y ⊓ W z)).hom (Y.presheaf.map (homOfLE inf_le_right).op (a z))
        rw [app_res p _ _ inf_le_left, app_res p _ _ inf_le_right, ha, ha]
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      · haveI : Subsingleton Γ(Y, W y ⊓ W z) := by
          have : W y ⊓ W z = ⊥ := by
            rw [eq_bot_iff]; intro x hx; exact (hn ⟨x, hx⟩).elim
          rw [this]; infer_instance
        exact Subsingleton.elim _ _
    have hcover : V ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hyW ⟨x, hx⟩⟩
    obtain ⟨g, hg, -⟩ := Y.sheaf.existsUnique_gluing' W V (fun y => homOfLE (hWV y)) hcover
      (fun y => a y) hcompat
    refine ⟨g, ?_⟩
    refine S.sheaf.eq_of_locally_eq' (fun y : V => p ⁻¹ᵁ W y) (p ⁻¹ᵁ V)
      (fun y => (Opens.map p.base).map (homOfLE (hWV y))) ?_ _ _ ?_
    · intro x hx
      exact Opens.mem_iSup.mpr ⟨⟨p x, hx⟩, hyW ⟨p x, hx⟩⟩
    · intro y
      change S.presheaf.map _ ((p.app V).hom g) = S.presheaf.map _ s
      have hgy : Y.presheaf.map (homOfLE (hWV y)).op g = a y := hg y
      refine (app_res p _ _ (hWV y) g).symm.trans ?_
      rw [hgy, ha]
  · have hVb : V = ⊥ := by
      rw [eq_bot_iff]; intro x hx; exact (hV ⟨⟨x, hx⟩⟩).elim
    subst hVb
    haveI : Subsingleton Γ(Y, ⊥) := inferInstance
    haveI : Subsingleton Γ(S, p ⁻¹ᵁ ⊥) := by
      have : p ⁻¹ᵁ (⊥ : Y.Opens) = ⊥ := by
        ext x; simp
      rw [this]; infer_instance
    exact ⟨fun a b _ => Subsingleton.elim a b, fun s => ⟨0, Subsingleton.elim _ _⟩⟩

end KLOS.Descent.Lnt

end
