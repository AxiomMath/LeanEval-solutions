module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Misc

set_option maxSynthPendingDepth 3

/-!
# A maximal irreducible subset of a zero locus is not a closed point

On an integral surface `X` of finite type over `k` and a section `σ` of a line bundle, every
maximal irreducible subset `C` of `Z(σ)` has a non-closed point (it is a curve, by Krull's
principal ideal theorem in an affine chart).  Used in node N-top of the Jouanolou argument.

## Main results
* `KLOS.Bertini.Jouanolou.Krull.mem_primeIdealOf_iff` : description of membership in the prime of
  a point of an affine open.
* `KLOS.Bertini.Jouanolou.Krull.exists_not_isClosed` : a maximal irreducible subset of `Z(σ)`
  contains a non-closed point.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou.Krull

variable {X : Scheme.{u}}

theorem mem_primeIdealOf_iff {W : X.Opens} (hW : IsAffineOpen W) (a : Γ(X, W)) (y : W) :
    a ∈ (hW.primeIdealOf y).asIdeal ↔ (y : X) ∉ X.basicOpen a := by
  rw [X.mem_basicOpen a y y.2, hW.primeIdealOf_eq_map_closedPoint]
  simp only [not_not]
  show (X.presheaf.germ W y y.2).hom a ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L : X.Modules} [IsInvertibleModule X L]

theorem exists_not_isClosed [IsIntegral X] [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) (σ : Γ(L, ⊤)) (C : Set X) (hCsub : C ⊆ zeroLocus L σ)
    (hCirr : IsIrreducible C)
    (hCmax : ∀ C' : Set X, C ⊆ C' → C' ⊆ zeroLocus L σ → IsIrreducible C' → C' = C) :
    ∃ x ∈ C, ¬ IsClosed ({x} : Set X) := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hZ : IsClosed (zeroLocus L σ) := Ratio.isClosed_zeroLocus σ
  have hCcl : IsClosed C := by
    have := hCmax (closure C) subset_closure (closure_minimal hCsub hZ) hCirr.closure
    rw [← this]; exact isClosed_closure
  set c := hCirr.genericPoint with hcdef
  have hcgen : IsGenericPoint c C := by
    have := hCirr.isGenericPoint_genericPoint_closure
    rwa [hCcl.closure_eq] at this
  have hcC : c ∈ C := hcgen.mem
  have hcclosed : IsClosed ({c} : Set X) := hall c hcC
  have hCc : C = {c} := by
    rw [← hcgen.def, hcclosed.closure_eq]
  -- the key minimality: a generization of `c` inside `Z(σ)` is `c`
  have key : ∀ y, y ∈ zeroLocus L σ → c ∈ closure ({y} : Set X) → y = c := by
    intro y hy hcy
    have h1 : C ⊆ closure ({y} : Set X) := by
      rw [hCc]; simpa using hcy
    have h2 : closure ({y} : Set X) ⊆ zeroLocus L σ := closure_minimal (by simpa using hy) hZ
    have h3 := hCmax _ h1 h2 isIrreducible_singleton.closure
    have : y ∈ closure ({y} : Set X) := subset_closure rfl
    rw [h3, hCc] at this
    exact this
  obtain ⟨W, hW, hcW, a, ha⟩ := Local.exists_affineOpen_zeroLocus_eq σ c
  haveI : Nonempty W := ⟨⟨c, hcW⟩⟩
  let m := (hW.primeIdealOf ⟨c, hcW⟩)
  haveI hmax : m.asIdeal.IsMaximal := hW.primeIdealOf_isMaximal_of_isClosed ⟨c, hcW⟩ hcclosed
  have hheight : m.asIdeal.height = 2 := Chart.height_maximal_eq_two (f := f) W hW hdim m.asIdeal
  have ham : a ∈ m.asIdeal := by
    rw [mem_primeIdealOf_iff]
    exact (ha c hcW).mp (hCsub hcC)
  have hmin : m.asIdeal ∈ (Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨hmax.isPrime, Ideal.span_le.mpr (by simpa using ham)⟩, ?_⟩
    rintro q ⟨hq, haq⟩ hqm
    let qs : PrimeSpectrum Γ(X, W) := ⟨q, hq⟩
    have hyW : hW.fromSpec qs ∈ W := by
      have h : hW.fromSpec qs ∈ Set.range hW.fromSpec := ⟨qs, rfl⟩
      rw [hW.range_fromSpec] at h
      exact h
    have hinj : Function.Injective hW.fromSpec :=
      (inferInstance : IsOpenImmersion hW.fromSpec).base_open.injective
    have hpid : hW.primeIdealOf ⟨hW.fromSpec qs, hyW⟩ = qs :=
      hinj (hW.fromSpec_primeIdealOf ⟨hW.fromSpec qs, hyW⟩)
    have haqs : a ∈ q := haq (Ideal.subset_span rfl)
    have hyZ : hW.fromSpec qs ∈ zeroLocus L σ := by
      refine (ha _ hyW).mpr ?_
      rw [← mem_primeIdealOf_iff hW a ⟨hW.fromSpec qs, hyW⟩, hpid]
      exact haqs
    have hspec : qs ⤳ m := (PrimeSpectrum.le_iff_specializes qs m).mp hqm
    have hspec' : hW.fromSpec qs ⤳ c := by
      have := hspec.map hW.fromSpec.continuous
      rwa [show hW.fromSpec m = c from hW.fromSpec_primeIdealOf ⟨c, hcW⟩] at this
    have hyc := key _ hyZ (specializes_iff_mem_closure.mp hspec')
    have hqm' : qs = m := by
      apply hinj
      rw [hyc]
      exact (hW.fromSpec_primeIdealOf ⟨c, hcW⟩).symm
    exact hqm' ▸ le_rfl
  haveI := Chart.isNoetherianRing_sections (f := f) W hW
  have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  rw [hheight] at this
  exact absurd this (by norm_num)

end KLOS.Bertini.Jouanolou.Krull
end
