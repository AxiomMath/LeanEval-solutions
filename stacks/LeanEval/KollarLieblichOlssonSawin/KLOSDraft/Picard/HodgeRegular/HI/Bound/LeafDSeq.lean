module

public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic

set_option maxSynthPendingDepth 3

/-!
# Subadditivity of `h⁰` along a short exact sequence (leaf (d), abstract part)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.HI.D

open KLOS.HI

theorem finrank_le_add_of_exact {k : Type u} [Field k] {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module k A] [Module k B] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hf : Function.Injective f) (hfg : Function.Exact f g)
    [FiniteDimensional k A] [FiniteDimensional k C] :
    Module.finrank k B ≤ Module.finrank k A + Module.finrank k C := by
  have hker : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hfg
  haveI : FiniteDimensional k (LinearMap.ker g) := by
    rw [hker]; infer_instance
  haveI : FiniteDimensional k B := by
    have := (LinearMap.quotKerEquivRange g).symm.finiteDimensional
    exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : Module.finrank k (LinearMap.ker g) = Module.finrank k A := by
    rw [hker]; exact (LinearEquiv.ofInjective f hf).finrank_eq.symm
  have h3 : Module.finrank k (LinearMap.range g) ≤ Module.finrank k C :=
    Submodule.finrank_le _
  omega

theorem hh_le_of_shortExact {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (h₁ : FiniteDimensional k (cohomologyOverField k g S.X₁ 0))
    (h₃ : FiniteDimensional k (cohomologyOverField k g S.X₃ 0)) :
    hh g S.X₂ 0 ≤ hh g S.X₁ 0 + hh g S.X₃ 0 := by
  obtain ⟨d, hinj, hab, -, -⟩ := exists_cohomologyOverField_longExactSequence k g hS
  exact finrank_le_add_of_exact (cohomologyOverFieldMap k g S.f 0).hom
    (cohomologyOverFieldMap k g S.g 0).hom hinj (hab 0)

end KLOS.HI.D

end
