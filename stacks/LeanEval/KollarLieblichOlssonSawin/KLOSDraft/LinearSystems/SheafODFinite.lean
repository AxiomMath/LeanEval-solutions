module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic

set_option maxSynthPendingDepth 3

/-!
# `L κ D` is finite-dimensional for a locally principal `D` on a normal proper `X`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem ord_germ_nonneg (a : Γ(X, ⊤)) (x : X) :
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    0 ≤ X.ord (X.germToFunctionField ⊤ a) x := by
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  by_cases ha : a = 0
  · simp [ha]
  have := Scheme.ord_le_smul (x := x) (U := ⊤) trivial ha 1
  have h1 : X.ord (1 : X.functionField) x = 0 := by
    by_cases hx : coheight x = 1
    · simp [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    · simp [hx]
  have h2 : a • (1 : X.functionField) = X.germToFunctionField ⊤ a := by
    rw [Algebra.smul_def]; simp; rfl
  rwa [h1, h2] at this

theorem finiteDimensional_L_of_locPrincipal {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    [IsProper f] (κ : Type u) [Field κ] [Algebra κ X.functionField] (hκ : IsConstantField X κ)
    {D : Div X} (hD : D.IsLocPrincipal) : FiniteDimensional κ (L κ D) := by
  classical
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have hfd := forall_finiteDimensional_cohomologyOverField_of_isProper K f (OD D)
    (OD_isCoherent hD) 0
  let W := (restrictScalarsOverBase K f).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj (OD D))
  haveI : FiniteDimensional K W :=
    LinearEquiv.finiteDimensional (cohomologyOverFieldZeroLinearIso K f (OD D)).toLinearEquiv
  obtain ⟨T, hT⟩ := Module.finite_def.1 (inferInstance : Module.Finite K W)
  have hsmul : ∀ (c : K) (w : W),
      ((show odGroup D ⊤ from c • w).1 : X.functionField) =
        X.germToFunctionField ⊤ (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom c) *
          (show odGroup D ⊤ from w).1 := by
    intro c w
    rw [← odGerm_of_nonempty ⊤]
    rfl
  have hr : ∀ c : K, ∃ r : κ, algebraMap κ X.functionField r = X.germToFunctionField ⊤
      (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom c) := fun c =>
    (hκ _).1 (Or.inl fun Z => by
      have := ord_germ_nonneg (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom c) Z.1
      simpa [divisorOf] using this)
  choose r hr using hr
  let e : L κ D ≃+ W := odSectionsEquiv κ D hκ
  have hsm : ∀ (c : K) (w : W), e.symm (c • w) = r c • e.symm w := by
    intro c w
    apply Subtype.ext
    change (show odGroup D ⊤ from c • w).1 = _
    rw [hsmul, Submodule.coe_smul, Algebra.smul_def, hr]
    rfl
  refine ⟨⟨T.image e.symm, ?_⟩⟩
  rw [eq_top_iff]
  intro ℓ _
  have hℓ : e ℓ ∈ Submodule.span K (T : Set W) := by rw [hT]; trivial
  have : ∀ w ∈ Submodule.span K (T : Set W), e.symm w ∈ Submodule.span κ
      ((T.image e.symm : Finset (L κ D)) : Set (L κ D)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [hsm]; exact Submodule.smul_mem _ _ hx
  simpa using this _ hℓ

end KLOS