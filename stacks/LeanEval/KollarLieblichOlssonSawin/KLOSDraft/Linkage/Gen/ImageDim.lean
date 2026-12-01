module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Frac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Restriction

set_option maxSynthPendingDepth 3

/-!
# Image dimension of a linear system giving an immersion on an open set
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.ModuleStalk Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.ImmersionEvaluationSurjective

universe u

namespace KLOS.Gen

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] {M : X.Modules} [Stacks.Ample.IsInvertibleModule X M] {N : ℕ}
  (b : Fin (N + 1) → Γ(M, ⊤)) (U0 : X.Opens)

theorem le_trdeg_functionField (r : ℕ) (hr : (r : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    letI := functionFieldAlgebra f
    (r : Cardinal) ≤ Algebra.trdeg k X.functionField := by
  letI := functionFieldAlgebra f
  have h := topologicalKrullDim_eq_trdeg f
  letI : Algebra k (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  rw [h] at hr
  have hr' : (r : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k (X.residueField (genericPoint X))) :=
    WithBot.coe_le_coe.1 (by simpa using hr)
  have hbij : Function.Bijective (IsLocalRing.residue X.functionField) := by
    exact ⟨(IsLocalRing.residue X.functionField).injective, Ideal.Quotient.mk_surjective⟩
  let e : X.functionField ≃ₐ[k] X.residueField (genericPoint X) :=
    AlgEquiv.ofBijective
      { (IsLocalRing.residue X.functionField) with
        commutes' := fun c => rfl } hbij
  rw [e.trdeg_eq]
  exact Cardinal.natCast_le_toENat.mp hr'

theorem imageDim_core (hη : genericPoint X ∈ U0)
    (hgen : GeneratesStalks fun j => pullbackGlobalSections U0.ι M (b j))
    (hφ : SurjectiveOnStalks (toPolynomialModel _ hgen (U0.ι ≫ f)))
    (r : ℕ) (hr : (r : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ (i : Fin (N + 1)) (hi : genericPoint X ∈ nvOpen M (b i)),
      ∃ (j : Fin r → Fin (N + 1)) (g : Fin r → Γ(X, nvOpen M (b i))),
        (∀ a, g a • resT (nvOpen M (b i)) (b i) = resT (nvOpen M (b i)) (b (j a))) ∧
        letI := functionFieldAlgebra f
        AlgebraicIndependent k (fun a => X.presheaf.germ (nvOpen M (b i)) (genericPoint X) hi (g a)) := by
  letI := functionFieldAlgebra f
  let η' : U0.toScheme := ⟨genericPoint X, hη⟩
  let sY : Fin (N + 1) → Γ((Scheme.Modules.pullback U0.ι).obj M, ⊤) :=
    fun j => pullbackGlobalSections U0.ι M (b j)
  obtain ⟨i, hi'⟩ := exists_mem_nvCover_of_generatesStalks sY hgen η'
  have hi : genericPoint X ∈ nvOpen M (b i) := by
    have := Stacks.RatioPullback.nvOpen_pullbackGlobalSections U0.ι M (b i)
    have h2 : η' ∈ nvOpen ((Scheme.Modules.pullback U0.ι).obj M) (sY i) := hi'
    rw [this] at h2
    exact h2
  refine ⟨i, hi, ?_⟩
  have hpre : nvCover sY i ≤ U0.ι ⁻¹ᵁ nvCover b i :=
    (Stacks.RatioPullback.nvOpen_pullbackGlobalSections U0.ι M (b i)).le
  have hratioY : ∀ j, U0.ι.appLE (nvCover b i) (nvCover sY i) hpre (ratio b i j) =
      ratio sY i j := by
    intro j
    have h := Stacks.RatioPullback.resO_ratio_pullbackGlobalSections U0.ι M b i j
      (le_refl _) hpre
    rw [Stacks.ChartImmersionFinish.resO_self] at h
    exact h.symm
  let σ := U0.ι.stalkMap η'
  have hσbij : Function.Bijective σ.hom :=
    (ConcreteCategory.isIso_iff_bijective σ).1 inferInstance
  have hσratio : ∀ j, σ.hom ((X.presheaf.germ (nvCover b i) (genericPoint X) hi) (ratio b i j)) =
      (U0.toScheme.presheaf.germ (nvCover sY i) η' hi') (ratio sY i j) := by
    intro j
    rw [← hratioY j]
    exact (germ_appLE U0.ι hpre η' hi' hi (ratio b i j)).symm
  have hσbase : ∀ c : k, σ.hom (baseGerm f (genericPoint X) c) =
      baseGerm (U0.ι ≫ f) η' c := by
    intro c
    have h : (U0.ι ≫ f).appTop = f.appTop ≫ U0.ι.appTop := rfl
    simp only [baseGerm, RingHom.comp_apply, h, CommRingCat.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply U0.ι ⊤ η' trivial _
  let σ' : X.functionField →+* U0.toScheme.presheaf.stalk η' := σ.hom
  have hσ'bij : Function.Bijective σ' := hσbij
  have hσ'base : ∀ c : k, σ' (baseGerm f (U0.ι η') c) = baseGerm (U0.ι ≫ f) η' c := hσbase
  have hσ'ratio : ∀ j, σ' (X.presheaf.germ (nvCover b i) (genericPoint X) hi (ratio b i j)) =
      (U0.toScheme.presheaf.germ (nvCover sY i) η' hi') (ratio sY i j) := hσratio
  let germX := X.presheaf.germ (nvCover b i) (genericPoint X) hi
  let gX : {j : Fin (N + 1) // j ≠ i} → X.functionField := fun j => germX (ratio b i j.1)
  have hevalσ : ∀ r' : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
      σ' (MvPolynomial.eval₂Hom (baseGerm f (genericPoint X)) (fun j => gX j) r') =
      MvPolynomial.eval₂Hom (baseGerm (U0.ι ≫ f) η')
        (fun j => (U0.toScheme.presheaf.germ (nvCover sY i) η' hi').hom (ratio sY i j.1)) r' := by
    intro r'
    have hc : σ'.comp (baseGerm f (U0.ι η')) = baseGerm (U0.ι ≫ f) η' :=
      RingHom.ext hσ'base
    have h2 := MvPolynomial.comp_eval₂Hom (baseGerm f (U0.ι η'))
      (fun j : {j : Fin (N + 1) // j ≠ i} => gX j) σ'
    exact (RingHom.congr_fun h2 r').trans
      (MvPolynomial.eval₂Hom_congr hc (funext fun j => hσ'ratio j.1) rfl)
  have hS : ∀ a : X.functionField, ∃ u ∈ Algebra.adjoin k (Set.range gX),
      ∃ v ∈ Algebra.adjoin k (Set.range gX), v ≠ 0 ∧ a * v = u := by
    intro a
    obtain ⟨p, q, hq, hpq⟩ := exists_frac_of_surjectiveOnStalks sY hgen (U0.ι ≫ f) hφ hi'
      (σ' a)
    have hmem : ∀ r' : MvPolynomial {j : Fin (N + 1) // j ≠ i} k,
        MvPolynomial.eval₂Hom (baseGerm f (genericPoint X)) (fun j => gX j) r' ∈
          Algebra.adjoin k (Set.range gX) := by
      intro r'
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r', rfl⟩
    refine ⟨_, hmem p, _, hmem q, ?_, ?_⟩
    · intro h0
      have h3 := hevalσ q
      rw [h0, map_zero] at h3
      exact hq.ne_zero h3.symm
    · apply hσ'bij.1
      rw [RingHom.map_mul, hevalσ, hevalσ]
      exact hpq
  obtain ⟨e, heS, hind⟩ := exists_algebraicIndependent_of_frac (k := k)
    (K := X.functionField) (Set.range gX) hS r (le_trdeg_functionField f r hr)
  choose j hj using fun a => heS a
  refine ⟨fun a => (j a).1, fun a => ratio b i (j a).1, fun a => ratio_smul b i (j a).1, ?_⟩
  have : (fun a => X.presheaf.germ (nvOpen M (b i)) (genericPoint X) hi (ratio b i (j a).1)) = e :=
    funext hj
  rw [this]
  exact hind

end KLOS.Gen

end
