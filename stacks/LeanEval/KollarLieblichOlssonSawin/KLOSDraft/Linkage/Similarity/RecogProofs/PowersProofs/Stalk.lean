module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import StacksFrontier.AlgebraicGeometry.TensorSectionPower.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.SectionPowerOpen
public import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.ModuleIso
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCotangentCut
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.StalkBasisGenericPoint

set_option maxSynthPendingDepth 3

/-!
# Stalk bases and nonvanishing (helpers for `Powers.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors

universe u

namespace KLOS.Lsim.PowersProofs

variable {X : Scheme.{u}} {N : X.Modules} {y : X}

/-- A stalk basis does not lie in `𝔪_y N_y`. -/
theorem IsStalkBasis.notMem_maximalSmul {e : N.presheaf.stalk y} (he : IsStalkBasis N y e) :
    e ∉ Stacks.ModuleStalk.maximalSmul N y := by
  intro h
  rw [← he.map_maximalIdeal] at h
  obtain ⟨a, ha, hae⟩ := Submodule.mem_map.1 h
  have : a = 1 := he.injective (by simpa using hae)
  rw [this] at ha
  exact (IsLocalRing.mem_maximalIdeal _).1 ha isUnit_one

/-- An element of a stalk with a basis which is not in `𝔪_y N_y` is a basis. -/
theorem isStalkBasis_of_notMem_maximalSmul {e m : N.presheaf.stalk y} (he : IsStalkBasis N y e)
    (hm : m ∉ Stacks.ModuleStalk.maximalSmul N y) : IsStalkBasis N y m := by
  obtain ⟨c, rfl⟩ := he.surjective m
  have : IsUnit c := by
    by_contra hc
    exact hm ((Stacks.ModuleStalk.smul_mem_maximalSmul_iff (M := N) c e).2 (Or.inl hc))
  exact he.smul_of_isUnit this

end KLOS.Lsim.PowersProofs

end
