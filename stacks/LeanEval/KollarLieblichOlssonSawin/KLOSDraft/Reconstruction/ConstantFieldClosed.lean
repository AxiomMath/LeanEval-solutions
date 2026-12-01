module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

set_option maxSynthPendingDepth 3

/-!
# The constant field of a normal scheme is algebraically closed in the function field

If `X` is an integral normal scheme, proper over `K`, an element of the function field `K(X)` which
is algebraic over `κ_X = Γ(X, ⊤)` lies in every local ring (they are integrally closed with
fraction field `K(X)`), hence is a global section.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- Sections of an integral scheme glue from a family of local sections with the same image in
the function field. -/
theorem exists_germToFunctionField_eq_of_forall_mem_range [IsIntegral X] (α : X.functionField)
    (h : ∀ x : X, α ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) :
    ∃ s : Γ(X, ⊤), X.germToFunctionField ⊤ s = α := by
  classical
  choose g hg using h
  have hex : ∀ x : X, ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)),
      X.presheaf.germ U x hx s = g x := fun x => X.presheaf.exists_germ_eq (g x)
  choose U hxU s hs using hex
  have hne : ∀ x, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
  have key : ∀ (x y : X) (hy : y ∈ U x),
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ (U x) y hy (s x)) = α := by
    intro x y hy
    have := hne x
    rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy,
      ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (hxU x), hs, hg]
  have hcover : (⊤ : X.Opens) ≤ iSup U := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  have compat : ∀ i j : X, X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
      X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j) := by
    intro i j
    refine TopCat.Presheaf.section_ext X.sheaf (U i ⊓ U j) _ _ fun z hz => ?_
    change X.presheaf.germ _ z hz _ = X.presheaf.germ _ z hz _
    have h1 := key i z hz.1
    have h2 := key j z hz.2
    rw [← h2] at h1
    have := IsFractionRing.injective (X.presheaf.stalk z) X.functionField h1
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact this
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) hcover s compat
  refine ⟨t, ?_⟩
  have e := ht (genericPoint X)
  have := hne (genericPoint X)
  have hk := key (genericPoint X) (genericPoint X) (hxU _)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (hxU _)] at hk
  rw [← hk, ← e]
  exact (X.presheaf.germ_res_apply (homOfLE le_top) (genericPoint X) _ t).symm

theorem isIntegrallyClosed_affineOpen [IsIntegral X] (hX : IsNormalScheme X) (U : X.affineOpens) :
    IsIntegrallyClosed Γ(X, U.1) := by
  rcases isEmpty_or_nonempty U.1 with h | h
  · have hU : U.1 = ⊥ := by
      exact eq_bot_iff.mpr fun x hx => (h.false ⟨x, hx⟩).elim
    have : Subsingleton Γ(X, U.1) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hU)
    infer_instance
  · exact (isNormal_iff_forall_affineOpen_normal X).mp (isNormal_of_isNormalScheme hX) U h

theorem mem_range_algebraMap_stalk_of_isIntegral [IsIntegral X] (hX : IsNormalScheme X)
    (α : X.functionField) (h : IsIntegral Γ(X, ⊤) α) (x : X) :
    α ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  have := (hX x).2
  have hx : IsIntegral (X.presheaf.stalk x) α := by
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, trivial⟩ : (⊤ : X.Opens))
    have := functionField_isScalarTower X ⊤ ⟨x, trivial⟩
    exact h.tower_top
  exact IsIntegrallyClosed.isIntegral_iff.mp hx

/-- **The constant field is algebraically closed in the function field** (normal case). -/
theorem algebraicClosure_constantField_eq_bot {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    [IsIntegral X] [IsProper f] (hX : IsNormalScheme X) :
    algebraicClosure (constantField f) X.functionField = ⊥ := by
  refine bot_unique fun α hα => ?_
  have hint : IsIntegral Γ(X, ⊤) α := (mem_algebraicClosure_iff.mp hα).isIntegral
  obtain ⟨s, hs⟩ := exists_germToFunctionField_eq_of_forall_mem_range α
    (mem_range_algebraMap_stalk_of_isIntegral hX α hint)
  exact Algebra.mem_bot.mpr ⟨s, hs⟩

end KLOS

end
