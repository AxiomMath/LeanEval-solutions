module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.Krull

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Components of the zero set of a section are curves (Krull)

On an integral locally noetherian scheme `S`, an irreducible component `E` of the zero set of a
section `σ ≠ 0` of an invertible sheaf is the closure of a codimension-one point.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Order

universe u

namespace KLOS.Lsim.Dense

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

theorem exists_codimOne_of_component {σ : Γ(L, ⊤)} (hne : zeroSetOf L σ ≠ Set.univ)
    {E : Set S} (hE : IsIrreducible E) (hEc : IsClosed E) (hEZ : E ⊆ zeroSetOf L σ)
    (hmax : ∀ F : Set S, IsIrreducible F → IsClosed F → E ⊆ F → F ⊆ zeroSetOf L σ → F ⊆ E) :
    ∃ d : CodimOne S, closure ({d.1} : Set S) = E := by
  obtain ⟨e, he⟩ := QuasiSober.sober hE hEc
  have heE : e ∈ E := he.mem
  have hZeq : zeroSetOf L σ = (Stacks.Chow.zeroSchemeOfSection S L σ).support := by
    have := Avoid.zeroLocus_eq_zeroSetOf' L σ
    unfold KLOS.Bertini.zeroLocus at this
    exact this.symm
  have heZ : e ∈ (Stacks.Chow.zeroSchemeOfSection S L σ).support := by
    have := hEZ heE
    rwa [hZeq] at this
  obtain ⟨y, hy, hye, hyc⟩ := KLOS.exists_specializes_coheight_le_one_of_mem_zeroScheme L σ heZ
  have hyZ : y ∈ zeroSetOf L σ := hZeq ▸ hy
  have hZc : IsClosed (zeroSetOf L σ) := Avoid.isClosed_zeroSetOf L σ
  have hcy : closure ({y} : Set S) ⊆ zeroSetOf L σ := closure_minimal (by simpa using hyZ) hZc
  have hEsub : E ⊆ closure ({y} : Set S) := by
    rw [← he.def]
    exact closure_minimal (by simpa using specializes_iff_mem_closure.1 hye) isClosed_closure
  have hback : closure ({y} : Set S) ⊆ E :=
    hmax _ isIrreducible_singleton.closure isClosed_closure hEsub hcy
  have hyeq : y = e := by
    have h1 : e ⤳ y := by
      rw [specializes_iff_mem_closure, he.def]; exact hback (subset_closure rfl)
    exact (inseparable_iff_specializes_and.2 ⟨h1, hye⟩).eq.symm
  subst hyeq
  have hne' : y ≠ genericPoint S := by
    intro h
    apply hne
    apply Set.eq_univ_of_univ_subset
    have : closure ({y} : Set S) = Set.univ := by rw [h]; exact genericPoint_spec S |>.def
    rw [← this]; exact hcy
  have hlt : y < genericPoint S := lt_of_spec_ne (genericPoint_specializes y) hne'
  have h1 : (1 : ℕ∞) ≤ coheight y := by
    have := Order.coheight_add_one_le hlt
    exact le_trans (le_add_self) this
  exact ⟨⟨y, le_antisymm hyc h1⟩, he.def⟩

end KLOS.Lsim.Dense

end
