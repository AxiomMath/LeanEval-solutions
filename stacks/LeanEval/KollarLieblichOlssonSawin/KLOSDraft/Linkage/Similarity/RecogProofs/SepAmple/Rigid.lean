module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Finite

set_option maxSynthPendingDepth 3

/-!
# Rigidity of sections of a trivial line bundle on an integral proper variety (helpers)

On an integral scheme `W` proper over a field, `Γ(W, 𝒪_W)` is a field (a finite-dimensional
domain), so if an invertible module `N` has a nowhere vanishing global section `u` then `N ≅ 𝒪_W`
(`isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ`) and every global section of `N` vanishes
nowhere or everywhere.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Lsim

theorem isUnit_of_ne_zero_globalSections {W : Scheme.{u}} {k : Type u} [Field k] [IsIntegral W]
    (g : W ⟶ Spec (.of k)) [IsProper g] (a : Γ(W, ⊤)) (ha : a ≠ 0) : IsUnit a := by
  letI : Algebra k Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have := forall_finiteDimensional_cohomologyOverField_unit k g 0
  have : FiniteDimensional k Γ(W, ⊤) := Module.Finite.equiv
    (cohomologyOverFieldZeroIsoSections k g (SheafOfModules.unit W.ringCatSheaf)).toLinearEquiv
  have : IsArtinianRing Γ(W, ⊤) := IsArtinianRing.of_finite k Γ(W, ⊤)
  have hf : IsField Γ(W, ⊤) := IsArtinianRing.isField_of_isDomain Γ(W, ⊤)
  obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha
  exact IsUnit.of_mul_eq_one b hb

theorem nv_dichotomy {W : Scheme.{u}} {k : Type u} [Field k] [IsIntegral W]
    (g : W ⟶ Spec (.of k)) [IsProper g] (N : W.Modules) [IsInvertibleModule W N]
    (u s : Γ(N, ⊤)) (hu : nonvanishingLocus N u = Set.univ) :
    nonvanishingLocus N s = ∅ ∨ nonvanishingLocus N s = Set.univ := by
  obtain ⟨a, ha, -⟩ := Stacks.NonvanishingSpelling.existsUnique_smul_eq W N u
    (W := ⊤) (by
      intro x _
      have : x ∈ nonvanishingLocus N u := hu ▸ Set.mem_univ x
      exact this) s
  have hs : s = a • u := by
    rw [← ha]; simp
  rw [hs, nonvanishingLocus_smul, hu, Set.inter_univ]
  by_cases h0 : a = 0
  · left; subst h0; simp
  · right
    have := isUnit_of_ne_zero_globalSections g a h0
    rw [Scheme.basicOpen_of_isUnit W this]
    simp

end KLOS.Lsim

end
