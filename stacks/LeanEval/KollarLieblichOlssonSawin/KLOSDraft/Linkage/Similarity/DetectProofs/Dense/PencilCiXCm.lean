module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Step
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.CohenMacaulayNeighbourhood
public import StacksFrontier.AlgebraicGeometry.Properties.Serre
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.Topology.Dimension.ClosedSubsetDimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Cohen-Macaulayness along a general complete intersection (helper lemmas)

* `cmLocus_isOpen`: the Cohen-Macaulay locus of a scheme of finite type over a field is open.
* `isCohenMacaulayLocalRing_of_normal_of_dim_le_two`: normal local rings of dimension `≤ 2`
  are Cohen-Macaulay (`S₂`).
* `dim_closure_add_stalk`: `dim closure {x} + dim 𝒪_{X,x} = dim X` on a variety.
* `dim_nonCM_le`: the non-CM locus of a normal variety of dimension `n` is closed of dimension
  `≤ n - 3`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Cm

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

private theorem cm_stalk_iff [IsLocallyNoetherian X] (U : X.Opens) (y : U.toScheme) :
    IsCohenMacaulayLocalRing (U.toScheme.presheaf.stalk y) ↔
      IsCohenMacaulayLocalRing (X.presheaf.stalk y.1) :=
  isCohenMacaulayLocalRing_iff_of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv

/-- The Cohen-Macaulay locus of a locally noetherian scheme locally of finite type over a field
is open. -/
theorem cmLocus_isOpen [IsLocallyNoetherian X] [LocallyOfFiniteType f] :
    IsOpen {x : X | IsCohenMacaulayLocalRing (X.presheaf.stalk x)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, -, hxU, hU⟩ := Stacks.PurityRamification.exists_isAffineOpen_isCohenMacaulay f x hx
  refine ⟨U, fun y hy => ?_, U.2, hxU⟩
  have h := (AlgebraicGeometry.isCohenMacaulay_tfae_stalk U.toScheme).out 1 2
  obtain ⟨hN, hcm⟩ := (h.mp hU).2 ⟨y, hy⟩
  exact (cm_stalk_iff U ⟨y, hy⟩).mp hcm

/-- A stalk of a normal locally noetherian scheme of dimension `≤ 2` is Cohen-Macaulay (`S₂`). -/
theorem isCohenMacaulayLocalRing_of_dim_le_two [IsLocallyNoetherian X] [IsNormal X] (x : X)
    (hd : ringKrullDim (X.presheaf.stalk x) ≤ 2) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) := by
  have hS2 := ((isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one X).mp
    inferInstance).1 x
  rw [isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay]
  unfold Module.IsMaximalCohenMacaulay
  refine le_antisymm (Module.depth_le_ringKrullDim _) ?_
  have : min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim (X.presheaf.stalk x)) =
      ringKrullDim (X.presheaf.stalk x) := min_eq_right (by exact_mod_cast hd)
  rwa [this] at hS2

/-- `dim closure {x} + dim 𝒪_{X,x} = dim X` on a variety. -/
theorem dim_closure_add_stalk (hX : NPVar X k f) {n : ℕ} (hn : topologicalKrullDim X = n)
    (x : X) :
    topologicalKrullDim (closure ({x} : Set X)) + ringKrullDim (X.presheaf.stalk x) = n := by
  haveI := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X f x
  rw [← h1, hn] at h2
  rw [h3]
  exact h2.symm

theorem arith_le {a d : WithBot ℕ∞} {n : ℕ} (h : a + d = n) (ha : 0 ≤ a) (hd : 3 ≤ d) :
    a ≤ ((n - 3 : ℕ) : WithBot ℕ∞) := by
  have hdb : d ≠ ⊥ := by
    rintro rfl
    simp at hd
  have hab : a ≠ ⊥ := by
    rintro rfl
    simp at ha
  obtain ⟨a', rfl⟩ := WithBot.ne_bot_iff_exists.mp hab
  obtain ⟨d', rfl⟩ := WithBot.ne_bot_iff_exists.mp hdb
  have h' : a' + d' = (n : ℕ∞) := by exact_mod_cast h
  have hd' : (3 : ℕ∞) ≤ d' := WithBot.coe_le_coe.1 hd
  have hdt : d' ≠ ⊤ := by
    rintro rfl
    simp at h'
  have hat : a' ≠ ⊤ := by
    rintro rfl
    simp at h'
  lift a' to ℕ using hat
  lift d' to ℕ using hdt
  have h'' : a' + d' = n := by exact_mod_cast h'
  have hd'' : 3 ≤ d' := by exact_mod_cast hd'
  have : a' ≤ n - 3 := by omega
  exact WithBot.coe_le_coe.2 (Nat.cast_le.2 this)

/-- The non-Cohen-Macaulay locus of a normal variety of dimension `n` is closed of dimension
`≤ n - 3`. -/
theorem nonCM_closed_dim_le [IsLocallyNoetherian X] (hX : NPVar X k f) {n : ℕ} (hn : topologicalKrullDim X = n) :
    IsClosed {x : X | ¬ IsCohenMacaulayLocalRing (X.presheaf.stalk x)} ∧
      topologicalKrullDim ({x : X | ¬ IsCohenMacaulayLocalRing (X.presheaf.stalk x)} : Set X) ≤
        ((n - 3 : ℕ) : WithBot ℕ∞) := by
  haveI := hX.isIntegral
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hcl : IsClosed {x : X | ¬ IsCohenMacaulayLocalRing (X.presheaf.stalk x)} := by
    rw [← isOpen_compl_iff]
    have := cmLocus_isOpen (X := X) (f := f)
    convert this using 1
    ext x
    simp
  refine ⟨hcl, ?_⟩
  refine topologicalKrullDim_le_of_forall_closure hcl fun x hx => ?_
  have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
    by_contra hlt
    apply hx
    apply isCohenMacaulayLocalRing_of_dim_le_two
    have hlt' : ringKrullDim (X.presheaf.stalk x) < 3 := not_le.mp hlt
    have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
      ringKrullDim_nonneg_of_nontrivial
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
      (show ringKrullDim (X.presheaf.stalk x) ≠ ⊥ from fun h => by simp [h] at hnn)
    rw [← hd] at hlt' ⊢
    induction d using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_lt_coe.1 hlt') (by simp)
    | coe m =>
      have : m < 3 := by exact_mod_cast WithBot.coe_lt_coe.1 hlt'
      exact WithBot.coe_le_coe.2 (show (m : ℕ∞) ≤ 2 by exact_mod_cast (show m ≤ 2 by omega))
  haveI : Nonempty (closure ({x} : Set X)) := ⟨⟨x, subset_closure rfl⟩⟩
  exact arith_le (dim_closure_add_stalk hX hn x) topologicalKrullDim_nonneg h3

/-- Global sections of a power of an invertible sheaf on an `NPVar` are finite dimensional. -/
theorem finiteDimensional_sections_tpow (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X L m)) := by
  haveI := hX.isProper
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  have : (tpow X L m).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
    (tpow X L m)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

/-- **A general complete intersection of `c = n - 2` sections misses a closed set of dimension
`≤ n - 3`.** -/
theorem generic_avoid [IsLocallyNoetherian X] [IsIntegral X] (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) :
    ∃ M : ℕ, ∀ (m' : Fin c → ℕ), (∀ i, M ≤ m' i) → ∀ Z : Set X, IsClosed Z →
      topologicalKrullDim Z ≤ ((n - 3 : ℕ) : WithBot ℕ∞) →
      IsGeneric f (fun j : Fin c => tpow X A (m' j)) {s | Disjoint (ciSet
        (fun j : Fin c => tpow X A (m' j)) s) Z} := by
  haveI := hX.isProper
  haveI : Infinite k := by haveI := hX.charZero; infer_instance
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨M₀, hM₀⟩ := KLOS.Serre.exists_nv_of_mem_sectionsVanishingOn f A hA ∅ isClosed_empty
  have hdim : topologicalKrullDim X ≠ ⊤ := by
    rw [hn]
    have h : ((n : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_lt_coe.2 (ENat.coe_lt_top n)
    exact ne_of_lt (lt_of_eq_of_lt (by norm_cast) h)
  refine ⟨M₀, fun m' hm' Z hNcl hNdim => ?_⟩
  have hbpf : ∀ i : Fin c, ∀ x : X, ∃ s : Γ(tpow X A (m' i), ⊤),
      x ∉ zeroSetOf (tpow X A (m' i)) s := by
    intro i x
    obtain ⟨s, -, hs⟩ := hM₀ (m' i) (hm' i) x (by simp)
    exact ⟨s, fun h => h hs⟩
  obtain ⟨s, hs⟩ := Avoid.exists_tuple_cut f hdim (fun j : Fin c => tpow X A (m' j)) hbpf hNcl
  haveI : ∀ i, FiniteDimensional k
      (Stacks.Bertini.globalSections k f ((fun j : Fin c => tpow X A (m' j)) i)) :=
    fun i => finiteDimensional_sections_tpow hX A _
  refine Avoid.isGeneric_disjoint f (fun j : Fin c => tpow X A (m' j)) Z hNcl ⟨s, ?_⟩
  rw [Set.disjoint_right]
  intro x hxZ hxci
  have hne : Nonempty (↥(Z ∩ ciSet (fun j : Fin c => tpow X A (m' j)) s)) := ⟨⟨x, hxZ, hxci⟩⟩
  have h0 := topologicalKrullDim_nonneg
    (T := ↥(Z ∩ ciSet (fun j : Fin c => tpow X A (m' j)) s))
  have h1 := add_le_add_left h0 ((c : ℕ) : WithBot ℕ∞)
  have h2 : ((c : ℕ) : WithBot ℕ∞) ≤ ((n - 3 : ℕ) : WithBot ℕ∞) := by
    refine le_trans ?_ (hs.trans hNdim)
    simpa [add_comm] using h1
  norm_cast at h2
  omega

/-- **Cohen-Macaulayness along a general complete intersection.**  (Proof of `ci_cm_general`
with `a = 1`.) -/
theorem cm_general [IsLocallyNoetherian X] [IsIntegral X] (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ G : Set (∀ j : Fin c, Γ(tpow X A (m' j), ⊤)),
        IsGeneric f (fun j : Fin c => tpow X A (m' j)) G ∧
        ∀ s' ∈ G, ∀ z ∈ ciSet (fun j : Fin c => tpow X A (m' j)) s',
          IsCohenMacaulayLocalRing (X.presheaf.stalk z) := by
  obtain ⟨M₀, hM₀⟩ := generic_avoid hX n hn hn3 A hA c hc
  obtain ⟨hNcl, hNdim⟩ := nonCM_closed_dim_le hX hn
  refine ⟨1, one_pos, M₀, fun m' hm' => ⟨_, hM₀ m' (fun i => (hm' i).1) _ hNcl hNdim, ?_⟩⟩
  intro s' hs' z hz
  by_contra hcm
  exact Set.disjoint_left.1 hs' hz hcm

end KLOS.Lsim.Dense.Cm

end
