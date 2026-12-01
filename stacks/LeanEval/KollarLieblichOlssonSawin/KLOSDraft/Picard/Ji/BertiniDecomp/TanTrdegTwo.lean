module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanTrdegRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TanTrdegField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Comp

set_option maxSynthPendingDepth 3

/-!
# Ji Lemma 2.12 for `n ≥ 3`: the tangent system has two independent ratios

`tan_ratios_of_veronese`: if `V ⊇ Veronese(s, e+2)` for a closed embedding by `s`, `x` a closed
point and `trdeg K(X) ≥ 3`, there are `t ∈ V ⊓ {𝔪ₓ²}` not vanishing at the generic point and two
algebraically independent ratios `σ/t`, `σ ∈ V ⊓ {𝔪ₓ²}`.

Route: with `a_j = s_j - c_j s_i ∈ 𝔪ₓ` and `ρ_j = s_j/s_i`, the ratios `(ρ_j - c_j)/(ρ_p - c_p)`
are ratios of `w·a_j` by `w·a_p` (`w = m·a_p`), and by `TanTrdegField` two of them are
algebraically independent.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Bertini KLOS.Bertini.Jouanolou
  KLOS.LeanEvalDefs
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective

universe u

namespace KLOS.Ji.Tan

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

theorem germ_oneIso_mem (x : X) (a0 : Γ(L, ⊤))
    (h : (L.presheaf.Γgerm x).hom a0 ∈ maxPowSmul L x 1) :
    tgerm L 1 x ((tensorPowModuleOneIso X L).inv.app ⊤ a0) ∈
      maxPowSmul (tensorPowModule X L ((1 : ℕ) : ℤ)) x 1 := by
  let e := tensorPowModuleOneIso X L
  rw [maxPowSmul_one_eq]
  have h1 := Stacks.ModuleStalk.mapFun_Γgerm e.hom x (e.inv.app ⊤ a0)
  have h' : e.hom.app ⊤ (e.inv.app ⊤ a0) = a0 := by
    have : e.inv.app ⊤ ≫ e.hom.app ⊤ = 𝟙 _ := by
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id]; rfl
    rw [← ConcreteCategory.comp_apply, this, ConcreteCategory.id_apply]
  have key : Stacks.ModuleStalk.mapFun e.hom x (tgerm L 1 x (e.inv.app ⊤ a0)) =
      (L.presheaf.Γgerm x).hom a0 := h1.trans (by rw [h'])
  refine (Stacks.ModuleStalk.mem_maximalSmul_mapFun_iff e x _).1 ?_
  rw [key, ← maxPowSmul_one_eq]
  exact h

theorem nonvanishing_oneIso {y : X} (a0 : Γ(L, ⊤)) (h : y ∈ nonvanishingLocus L a0) :
    y ∈ nonvanishingLocus (tensorPowModule X L ((1 : ℕ) : ℤ))
      ((tensorPowModuleOneIso X L).inv.app ⊤ a0) := by
  have := AlgebraicGeometry.Cube.nonvanishingLocus_hom_app_top_of_iso
    (tensorPowModuleOneIso X L).symm a0
  rw [Set.ext_iff] at this
  exact (this y).2 h

theorem oneIso_sub_mem_veronese {N : ℕ} (s : Fin (N + 1) → Γ(L, ⊤)) (i j : Fin (N + 1)) (c : k) :
    (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from
      (tensorPowModuleOneIso X L).inv.app ⊤
        ((ofSec f L (s j) - c • ofSec f L (s i) : Stacks.Bertini.globalSections k f L) :
          Γ(L, ⊤))) ∈ KLOS.Ji.Veronese f s 1 := by
  let e := tensorPowModuleOneIso X L
  obtain ⟨r, hr⟩ : ∃ r : Γ(X, ⊤), r = Stacks.Bertini.baseRingHom k f c := ⟨_, rfl⟩
  have e1 : e.inv.app ⊤ ((ofSec f L (s j) - c • ofSec f L (s i) :
      Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
      e.inv.app ⊤ (s j) - r • e.inv.app ⊤ (s i) := by
    have e0 : ((ofSec f L (s j) - c • ofSec f L (s i) :
        Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) = s j - r • s i := by
      subst hr; rfl
    rw [e0, map_sub, Scheme.Modules.Hom.app_smul]
  have e2 : (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from
      e.inv.app ⊤ ((ofSec f L (s j) - c • ofSec f L (s i) :
        Stacks.Bertini.globalSections k f L) : Γ(L, ⊤))) =
      (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from
        e.inv.app ⊤ (s j)) - c • (show Stacks.Bertini.globalSections k f
          (tensorPowModule X L ((1 : ℕ) : ℤ)) from e.inv.app ⊤ (s i)) := by
    subst hr; exact e1
  rw [e2]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.base j, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, KLOS.Ji.IsMonomial.base i, rfl⟩))

theorem tan_ratios_of_veronese [IsAlgClosed k] [IsIntegral X] [LocallyOfFiniteType f] {N : ℕ}
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (him : IsClosedImmersion (toProjectiveSpaceOver s hs f)) (e : ℕ)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)))
    (hV : KLOS.Ji.Veronese f s (e + 1 + 1) ≤ V) {x : X} (hx : IsClosed ({x} : Set X))
    (hk : letI := KLOS.functionFieldAlgebra f; (3 : Cardinal) ≤ Algebra.trdeg k X.functionField) :
    letI := KLOS.functionFieldAlgebra f
    ∃ t : Stacks.Bertini.globalSections k f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)),
      t ∈ V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) x ∧
      genericPoint X ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ))
        (t : Γ(tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ), ⊤)) ∧
      ∃ z : Fin 2 → X.functionField,
        (∀ i, ∃ σ ∈ V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) x,
          IsRatio (L := tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ))
            (t : Γ(tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ), ⊤))
            (σ : Γ(tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ), ⊤)) (z i)) ∧
        AlgebraicIndependent k z := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  have hηi : genericPoint X ∈ nvCover s i :=
    (nvCover s i).isOpen.stableUnderGeneralization (genericPoint_specializes x) hi
  obtain ⟨ρ, hρR, hfrac⟩ := exists_frac_ratios (f := f) s hs him hηi
  obtain ⟨c, hc⟩ := exists_jetOne_family (f := f) s hx hi
  obtain ⟨p, hp0, z, hz, hind⟩ := exists_two_algIndep_ratios ρ (fun j => c j.1) hfrac hk
  -- the sections `a_j = s_j - c_j s_i`
  let a : Fin (N + 1) → Γ(L, ⊤) := fun j =>
    ((ofSec f L (s j) - c j • ofSec f L (s i) : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤))
  let a1 : Fin (N + 1) → Γ(tensorPowModule X L ((1 : ℕ) : ℤ), ⊤) :=
    fun j => (tensorPowModuleOneIso X L).inv.app ⊤ (a j)
  have hRa : ∀ j : {j : Fin (N + 1) // j ≠ i}, IsRatio (L := L) (s i) (a j.1)
      (ρ j - algebraMap k X.functionField (c j.1)) := fun j => by
    have h1 := Ratio.isRatio_sub (hρR j)
      (Ratio.isRatio_smul_scalar (L := L) (Stacks.Bertini.baseRingHom k f (c j.1))
        (Ratio.isRatio_self (s i)))
    rw [mul_one] at h1
    exact h1
  have hηs : genericPoint X ∉ KLOS.Bertini.zeroLocus L (s i) := by
    rw [Ratio.mem_zeroLocus_iff, not_not]; exact hηi
  have hηa : genericPoint X ∈ nonvanishingLocus L (a p.1) := by
    have := Ratio.notMem_zeroLocus_of_isRatio hηs (hRa p) hp0
    rwa [KLOS.Ji.Comp.zeroLocus_eq_compl, Set.mem_compl_iff, not_not] at this
  have hηa1 := nonvanishing_oneIso (a p.1) hηa
  have ha : ∀ j, (show Stacks.Bertini.globalSections k f (tensorPowModule X L ((1 : ℕ) : ℤ)) from
      a1 j) ∈ KLOS.Ji.Veronese f s 1 := fun j => oneIso_sub_mem_veronese s i j (c j)
  have hag : ∀ j, tgerm L 1 x (a1 j) ∈ maxPowSmul (tensorPowModule X L ((1 : ℕ) : ℤ)) x 1 :=
    fun j => germ_oneIso_mem x (a j) (hc j)
  obtain ⟨w, hw, hwj⟩ := exists_mulFactor s hs (x := x) e a1 ha hag p.1 hηa1
  have hmem : ∀ j, (show Stacks.Bertini.globalSections k f
      (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) from mul1 (L := L) w (a1 j)) ∈
      V ⊓ KLOS.Ji.tanSub f (tensorPowModule X L ((e + 1 + 1 : ℕ) : ℤ)) x :=
    fun j => ⟨hV (hwj j).1, (hwj j).2⟩
  refine ⟨_, hmem p.1, ?_, z, fun i' => ?_, hind⟩
  · rw [KLOS.Ji.Comp.zeroLocus_eq_compl, Set.mem_compl_iff, not_not]
    exact nonvanishing_mulSec L (e + 1) 1 w (a1 p.1) hw hηa1
  · obtain ⟨j, hj⟩ := hz i'
    refine ⟨_, hmem j.1, ?_⟩
    rw [hj]
    have hR1 := fun j' : {j : Fin (N + 1) // j ≠ i} =>
      isRatio_iso (tensorPowModuleOneIso X L).symm (hRa j')
    have hdiv := Ratio.isRatio_div (hR1 p) (hR1 j) hp0
    exact isRatio_mulSec_right_nat (e + 1) 1 w hdiv

end KLOS.Ji.Tan

end
