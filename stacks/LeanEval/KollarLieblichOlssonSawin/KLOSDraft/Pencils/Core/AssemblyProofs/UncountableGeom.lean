module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.UncountableAlgebra
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints

set_option maxSynthPendingDepth 3

/-!
# Uncountably many closed points on a curve (geometric input of N-U3)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS.Pcore

theorem uncountable_closedPoints_aux {X : Scheme.{u}} {k : Type u} [Field k] [Uncountable k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {c : X} (hc : height c = 1) :
    ¬ Set.Countable {p : X | IsClosed ({p} : Set X) ∧ p ∈ closure {c}} := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨_, ⟨U, hU0, rfl⟩, hcU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ c) isOpen_univ
  have hU' : IsAffineOpen U := hU0
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  haveI := Stacks.Algebraization.CurveThroughPoints.finiteType_sections f hU'
  haveI : IsOpenImmersion hU'.fromSpec := hU'.isOpenImmersion_fromSpec
  set q := hU'.primeIdealOf ⟨c, hcU⟩ with hq
  -- closed points of `Spec Γ(X,U)` are closed in `X`
  have hclosed : ∀ P : PrimeSpectrum Γ(X, U), IsClosed ({P} : Set (Spec Γ(X, U))) →
      IsClosed ({hU'.fromSpec P} : Set X) := by
    intro P hP
    apply isClosed_singleton_of_isLocallyClosed_singleton
    rw [show ({hU'.fromSpec P} : Set X) = hU'.fromSpec '' {P} from Set.image_singleton.symm]
    exact hP.isLocallyClosed.image hU'.fromSpec.isOpenEmbedding.isInducing
      (IsImmersion.isLocallyClosed_range)
  have hnf : ¬ IsField (Γ(X, U) ⧸ q.asIdeal) := by
    intro hF
    haveI : q.asIdeal.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr hF
    have h1 : IsClosed ({q} : Set (Spec Γ(X, U))) :=
      PrimeSpectrum.isClosed_singleton_iff_isMaximal q |>.mpr inferInstance
    have h2 := hclosed q h1
    rw [hq, hU'.fromSpec_primeIdealOf] at h2
    have := Scheme.height_of_isClosed h2
    rw [hc] at this
    exact one_ne_zero this
  haveI : IsDomain (Γ(X, U) ⧸ q.asIdeal) := Ideal.Quotient.isDomain q.asIdeal
  intro hcount
  apply Pcore.not_countable_maximal (k := k) hnf
  let mk := Ideal.Quotient.mk q.asIdeal
  have hsurj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  let Ψ : Ideal (Γ(X, U) ⧸ q.asIdeal) → X := fun M =>
    if h : M.IsMaximal then
      hU'.fromSpec ⟨M.comap mk, (Ideal.comap_isMaximal_of_surjective mk hsurj).isPrime⟩
    else c
  have hmaxA : ∀ M : Ideal (Γ(X, U) ⧸ q.asIdeal), M.IsMaximal → (M.comap mk).IsMaximal :=
    fun M hM => Ideal.comap_isMaximal_of_surjective mk hsurj
  have hΨ : ∀ M, (hM : M.IsMaximal) → Ψ M =
      hU'.fromSpec ⟨M.comap mk, (hmaxA M hM).isPrime⟩ := fun M hM => by simp [Ψ, hM]
  refine Set.MapsTo.countable_of_injOn (f := Ψ) (t := {p : X | IsClosed ({p} : Set X) ∧
    p ∈ closure {c}}) ?_ ?_ hcount
  · intro M hM
    rw [hΨ M hM]
    refine ⟨hclosed _ (PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.mpr (hmaxA M hM)), ?_⟩
    rw [← specializes_iff_mem_closure]
    have h1 : q ≤ (⟨M.comap mk, (hmaxA M hM).isPrime⟩ : PrimeSpectrum Γ(X, U)) := by
      intro a ha
      change mk a ∈ M
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact M.zero_mem
    have h2 := ((PrimeSpectrum.le_iff_specializes _ _).mp h1).map hU'.fromSpec.continuous
    have h3 : hU'.fromSpec q = c := hU'.fromSpec_primeIdealOf ⟨c, hcU⟩
    rwa [h3] at h2
  · intro M₁ hM₁ M₂ hM₂ h
    rw [hΨ M₁ hM₁, hΨ M₂ hM₂] at h
    have h' := hU'.fromSpec.isOpenEmbedding.injective h
    have h'' : M₁.comap mk = M₂.comap mk := congrArg (fun P : PrimeSpectrum _ => P.asIdeal) h'
    exact Ideal.comap_injective_of_surjective mk hsurj h''

end KLOS.Pcore

end
