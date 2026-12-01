module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1F

set_option maxSynthPendingDepth 3

/-!
# The cohomological step, abstract form
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  MonoidalCategory Opposite

universe u

namespace KLOS.P648.NM

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {k : Type u} [Field k]

/-- The twisted short exact sequence `0 ⟶ N ⟶ N ⊗ M ⟶ i_* i^* (N ⊗ M) ⟶ 0` for the zero scheme
`D` of a regular section. -/
theorem twist_shortExact {Y : Scheme.{u}} (Mm : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property Mm]
    (sec : Mm.sections) (hreg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property sec)
    (D : Y.IdealSheafData) (hDeq : D = zeroScheme Y Mm (sec.eval (op ⊤)))
    (N : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property N] :
    ∃ w : ((ρ_ N).inv ≫ N ◁ Mm.unitHomEquiv.symm sec) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app (N ⊗ Mm) = 0,
      (ShortComplex.mk ((ρ_ N).inv ≫ N ◁ Mm.unitHomEquiv.symm sec)
        ((Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app (N ⊗ Mm)) w).ShortExact := by
  subst hDeq
  exact shortExact_zeroScheme_twist_of_isRegularSection Y Mm sec hreg N


theorem surjective_restrict_abstract {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)} [IsProper g]
    (Mm L : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property Mm]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (sec : Mm.sections) (hreg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property sec)
    (D : Y.IdealSheafData) (hDeq : D = zeroScheme Y Mm (sec.eval (op ⊤)))
    (m : ℕ) (hm : 1 ≤ m)
    (τ : ∀ n : ℕ, (tensorPowModule Y L (n : ℤ) ⊗ Mm) ≅ tensorPowModule Y L ((n + m : ℕ) : ℤ))
    (hD : Scheme.Modules.IsAmple D.subscheme ((Scheme.Modules.pullback D.subschemeι).obj L)) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → m ∣ N →
      Function.Surjective (pullbackGlobalSections D.subschemeι (tensorPowModule Y L (N : ℤ))) := by
  haveI : IsInvertibleModule Y L :=
    inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨n₀, hn₀⟩ := serre_on_zeroScheme k D.subschemeι (g := g) L hD
  have hSE := fun n : ℕ => twist_shortExact Mm sec hreg D hDeq (tensorPowModule Y L (n : ℤ))
  choose w hSE using hSE
  have hfin : ∀ n : ℕ, FiniteDimensional k (cohomologyOverField k g (tensorPowModule Y L (n : ℤ)) 1) :=
    fun n => forall_finiteDimensional_cohomologyOverField_of_isProper k g _
      (Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Y _) 1
  have hX3 : ∀ n : ℕ, n₀ ≤ n + m →
      IsZero (cohomologyOverField k g ((Scheme.Modules.pushforward D.subschemeι).obj
        ((Scheme.Modules.pullback D.subschemeι).obj (tensorPowModule Y L (n : ℤ) ⊗ Mm))) 1) := by
    intro n hn
    exact (hn₀ (n + m) hn).of_iso (cohomologyOverFieldIso k g
      ((Scheme.Modules.pushforward D.subschemeι).mapIso
        ((Scheme.Modules.pullback D.subschemeι).mapIso (τ n))) 1)
  obtain ⟨n₁, h₁⟩ := exists_surjective_app_top_of_stable k g m n₀ hm
    (fun n => tensorPowModule Y L (n : ℤ)) hfin
    (fun n => ShortComplex.mk _ _ (w n)) hSE (fun n => Iso.refl _) τ hX3
  refine ⟨n₁ + m, fun N hN hdvd => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + m := ⟨N - m, by omega⟩
  exact surjective_pullbackGlobalSections_of_iso D.subschemeι (τ n)
    (h₁ n (by omega) ((Nat.dvd_add_left (dvd_refl m)).mp hdvd))

end KLOS.P648.NM

end
