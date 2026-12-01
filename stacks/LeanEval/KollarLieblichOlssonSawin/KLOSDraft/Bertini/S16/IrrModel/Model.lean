module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.ModelLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Helpers
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedDefs
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem

set_option maxSynthPendingDepth 3

/-!
# Projective model of an immersion given by a generating family (Bertini 10.1.16(1), leaf)

Let `T` be an integral `k`-scheme of finite type with an invertible module `M` and a generating
family `c₀,…,c_N` of global sections whose morphism `ν : T ⟶ ℙᴺ_k` is an immersion.  Then the
scheme-theoretic image `Y` of `ν` (a closed integral subscheme of `ℙᴺ_k`) is proper, `ν` factors
through an open immersion `ι : T ⟶ Y`, `M_Y = 𝒪(1)|_Y` is ample, `VY` = the linear forms
`T_i|_Y`, and the hyperplane sections correspond.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.Bertini.S16.IrrModel

variable {k : Type u} [Field k]

/-- **Leaf: projective model of an immersion** (the closure of the image, with reduced structure). -/
theorem exists_model_of_immersion {T : Scheme.{u}} (g : T ⟶ Spec (.of k)) [IsIntegral T]
    [LocallyOfFiniteType g] [QuasiCompact g]
    {M : T.Modules} [IsInvertibleModule T M] {N : ℕ} (c : Fin (N + 1) → Γ(M, ⊤))
    (hc : GeneratesStalks c) (him : IsImmersion (toProjectiveSpaceOver c hc g)) :
    ∃ (Y : Scheme.{u}) (gY : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper gY)
      (M' : Y.Modules) (_ : IsInvertibleModule Y M') (VY : LinSys gY M')
      (_ : FiniteDimensional k VY) (ρ : (Fin (N + 1) → k) →ₗ[k] VY) (ι : T ⟶ Y),
      IsOpenImmersion ι ∧ Scheme.Modules.IsAmple Y M' ∧ IsBaseFree VY ∧
      Function.Surjective ρ ∧
      ∀ a, ι ⁻¹' locus (ρ a) = zeroLocus M (KLOS.hyperplaneSection g c a) := by
  classical
  set h := toProjectiveSpaceOver c hc g with hh
  haveI : IsProper (PNhom k N) := projectiveSpaceOver_isProper N (Spec (.of k))
  haveI : QuasiCompact h := by
    haveI : QuasiCompact (h ≫ PNhom k N) := by
      rw [hh, toProjectiveSpaceOver_fst]; infer_instance
    exact QuasiCompact.of_comp h (PNhom k N)
  haveI := isIntegral_image h
  set i := h.imageι with hi
  set ι := h.toImage with hιdef
  have hι : ι ≫ i = h := Scheme.Hom.toImage_imageι h
  set gY : h.image ⟶ Spec (.of k) := i ≫ PNhom k N with hgY
  haveI : IsProper gY := inferInstance
  haveI hM' := isInvertible_pullback_O1 (k := k) (N := N) i
  set ysec : Fin (N + 1) → Γ((Scheme.Modules.pullback i).obj (O1 k N), ⊤) :=
    fun j => pullbackGlobalSections i (O1 k N) (coordSec k N j) with hysec
  let ysec' : Fin (N + 1) → Stacks.Bertini.globalSections k gY
      ((Scheme.Modules.pullback i).obj (O1 k N)) := fun j => ysec j
  let ρ0 : (Fin (N + 1) → k) →ₗ[k]
      Stacks.Bertini.globalSections k gY ((Scheme.Modules.pullback i).obj (O1 k N)) :=
    Fintype.linearCombination k ysec'
  have hρ0 : ∀ a, (show Γ((Scheme.Modules.pullback i).obj (O1 k N), ⊤) from ρ0 a) =
      KLOS.hyperplaneSection gY ysec a := by
    intro a
    simp only [ρ0, Fintype.linearCombination_apply]
    rfl
  refine ⟨h.image, gY, inferInstance, inferInstance, _, hM', LinearMap.range ρ0,
    inferInstance, ρ0.rangeRestrict, ι, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact isAmple_pullback_O1 i
  · intro y
    obtain ⟨j, hj⟩ := exists_coordSec_notMem_zeroLocus (i.base y)
    refine ⟨(ysec j : Stacks.Bertini.globalSections k gY
      ((Scheme.Modules.pullback i).obj (O1 k N))), ?_, ?_⟩
    · exact ⟨Pi.single j 1, by simp only [ρ0]; rw [Fintype.linearCombination_apply_single, one_smul]⟩
    · rw [hysec]
      simp only
      rw [zeroLocus_pullbackGlobalSections]
      exact hj
  · exact ρ0.surjective_rangeRestrict
  · intro a
    have h5 := zeroLocus_hyperplaneSection_eq g c hc i ι hι a
    rw [h5]
    have : ∀ x, (x ∈ locus (ρ0.rangeRestrict a)) ↔
        x ∈ zeroLocus ((Scheme.Modules.pullback i).obj (O1 k N))
          (KLOS.hyperplaneSection gY ysec a) := by
      intro x
      rw [← hρ0 a]
      exact Iff.rfl
    ext x
    exact this _

end KLOS.Bertini.S16.IrrModel

end
