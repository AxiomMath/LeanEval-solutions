module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIMonomial
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Trivialize
public import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios
public import StacksFrontier.AlgebraicGeometry.Cube.SectionNeighbourhood

set_option maxSynthPendingDepth 3

/-!
# Non-vanishing of degree-`d` monomials

If `s_i` does not vanish at `x`, then the monomial `s_i^d` of `Veronese s d` does not vanish at `x`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

open Stacks.TensorPowers (natTensorPow)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} {L₀ : X.Modules} [IsInvertibleModule X L₀] {N : ℕ}

theorem exists_monomial_nonvanishing (s : Fin (N + 1) → Γ(L₀, ⊤)) (i : Fin (N + 1)) (x : X)
    (hx : x ∈ nonvanishingLocus L₀ (s i)) (d : ℕ) (hd : 1 ≤ d) :
    ∃ u : Γ(tensorPowModule X L₀ (d : ℤ), ⊤), IsMonomial s d u ∧
      x ∈ nonvanishingLocus (tensorPowModule X L₀ (d : ℤ)) u := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨_, IsMonomial.base i, ?_⟩
    have := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso
      (tensorPowModuleOneIso X L₀).symm (s i)
    rw [Set.ext_iff] at this
    exact (this x).2 hx
  | succ n hn ih =>
    obtain ⟨t, ht, hxt⟩ := ih
    refine ⟨_, IsMonomial.mul ht i, ?_⟩
    have h1 := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso
      (tensorPowModuleOneIso X L₀).symm (s i)
    have e := CIA.mulSec_eq_mulSections L₀ n 1 t ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i))
    have hn := Stacks.AlgebraicGeometry.ProjChartFromRatios.nonvanishingOpen_mulSections
      (L := L₀) (n := n) (m := 1) t ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i))
    rw [e]
    have h2 : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X (natTensorPow L₀ (n + 1)) (mulSections L₀ t ((tensorPowModuleOneIso X L₀).inv.app ⊤ (s i))) := by
      rw [hn]
      refine ⟨hxt, ?_⟩
      rw [Set.ext_iff] at h1
      exact (h1 x).2 hx
    exact h2

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem ContainsVeronese.exists_not_mem_zeroLocus {d : ℕ}
    {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))}
    (h : ContainsVeronese f L₀ d V) (hd : 1 ≤ d) (x : X) :
    ∃ w ∈ V, x ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ)) w := by
  obtain ⟨N, s, hs, -, hV⟩ := h
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks s hs x
  obtain ⟨u, hu, hxu⟩ := exists_monomial_nonvanishing s i x
    hi d hd
  refine ⟨u, hV (Submodule.subset_span ⟨u, hu, rfl⟩), ?_⟩
  rw [KLOS.Bertini.Jouanolou.PencilProofs.zeroLocus_eq_compl]
  exact fun hc => hc hxu

end KLOS.Ji

end
