module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.LiftCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.NoNowhereVanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue2

set_option maxSynthPendingDepth 3

/-!
# The geometric content of `exists_hilbert_member_gen`

For `m ≫ 0` the hyperplane sections of the curve `C` by the members `a₀ + w`, `w ∈ ker(res_U)`, of
the affine family form an irreducible family over `𝔸^N`: the member is a single point as soon as a
suitable irreducible polynomial `Φ ∈ k[T₁,…,T_N][X]` (the minimal polynomial of a primitive element
of the function field of the incidence variety over `k(T)`) specializes to an irreducible
polynomial and a nonzero polynomial `G` does not vanish.  (Pure geometry; no Hilbertianity.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE.Gen

open KLOS.Bertini KLOS.Link.Lift

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- **Geometric leaf.**  See the module docstring. -/
theorem exists_family_geo [IsProper f] (h : NPVar X k f)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) (C : Set X)
    (hC : IsClosed C ∧ IsIrreducible C) (hCdim : topologicalKrullDim C = 1)
    {U : Scheme.{u}} (ι : U ⟶ X) [IsClosedImmersion ι] [IsFinite (ι ≫ f)] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L m),
      (∀ y : U, ι y ∈ Stacks.Ample.nonvanishingLocus _ (secA a₀)) →
      ∃ (Φ : Polynomial (MvPolynomial (Fin (Module.finrank k
            ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m))))) k))
        (G : MvPolynomial (Fin (Module.finrank k
            ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m))))) k),
        Irreducible Φ ∧ 0 < Φ.natDegree ∧ G ≠ 0 ∧
        ∀ a : Fin (Module.finrank k
            ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)))) → k,
          MvPolynomial.eval a G ≠ 0 → Irreducible (Φ.map (MvPolynomial.eval a)) →
          ∃ c : X, C ∩ KLOS.Bertini.zeroLocus (tensorPowModule X L m)
            (secA (a₀ + ∑ i, a i • ((Module.finBasis k
              ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m))) i :
                ↥(LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)))) :
                  Stacks.Bertini.globalSections k f (tensorPowModule X L m)))) = {c} := by
  haveI := h.charZero
  obtain ⟨m₂, hm₂⟩ := serre_generated h L hL ι
  refine ⟨max m₂ 1, fun m hm a₀ hnv => ?_⟩
  have hm2 : m₂ ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm)
  have hMamp : Scheme.Modules.IsAmple X (tensorPowModule X L m) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X _).1 (isAmple_tensorPowModule L hL hm3)
  let j : redSub C ⟶ X := redSubι C
  haveI : IsClosedImmersion j := inferInstance
  haveI hint : IsIntegral (redSub C) := KLOS.Link.LP.redSub_isIntegral hC
  haveI : IsProper (j ≫ f) := inferInstance
  have hdimY : topologicalKrullDim (redSub C) = 1 := by
    obtain ⟨e, -⟩ := KLOS.Link.Res.BP2.bpGlue2_homeo_redSub C hC.1
    rw [e.isHomeomorph.topologicalKrullDim_eq]; exact hCdim
  let M := tensorPowModule X L m
  let N := (Scheme.Modules.pullback j).obj M
  haveI : IsInvertibleModule (redSub C) N := inferInstance
  have hNamp : Scheme.Modules.IsAmple (redSub C) N :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion j M hMamp
  have hnc : ∀ u : Γ(N, ⊤), Stacks.Ample.nonvanishingLocus N u ≠ Set.univ :=
    fun u => nonvanishingLocus_ne_univ_of_isAmple (j ≫ f) hdimY N hNamp u
  let W := LinearMap.ker (resLin (f := f) ι M)
  let b := Module.finBasis k ↥W
  have hbpf : ∀ y : redSub C, y ∈ Stacks.Ample.nonvanishingLocus N (secA (resLin (f := f) j M a₀)) ∨
      ∃ i, y ∈ Stacks.Ample.nonvanishingLocus N (secA (resLin (f := f) j M (b i : _))) := by
    intro y
    by_cases hy : j y ∈ Set.range ι
    · left
      obtain ⟨u, hu⟩ := hy
      have := hnv u
      rw [hu] at this
      change y ∈ Stacks.Ample.nonvanishingLocus N (pullbackGlobalSections j M (secA a₀))
      rw [nonvanishingLocus_pullbackGlobalSections]
      exact this
    · right
      obtain ⟨s, hs0, hsy⟩ := hm₂ m hm2 (j y) hy
      let s' : Stacks.Bertini.globalSections k f M := s
      have hsW : s' ∈ W := by
        change resLin (f := f) ι M s' = 0
        rw [resLin_apply]; exact hs0
      have hsum := b.sum_repr ⟨_, hsW⟩
      have hs' : s' =
          ∑ i, (b.repr ⟨_, hsW⟩ i) • ((b i : W) : Stacks.Bertini.globalSections k f M) := by
        have h2 := congrArg (fun z : W => (z : Stacks.Bertini.globalSections k f M)) hsum
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2.symm
      have hy1 : y ∈ Stacks.Ample.nonvanishingLocus N
          (secA (resLin (f := f) j M (∑ i, (b.repr ⟨_, hsW⟩ i) • ((b i : W) :
            Stacks.Bertini.globalSections k f M)))) := by
        rw [← hs']
        change y ∈ Stacks.Ample.nonvanishingLocus N (pullbackGlobalSections j M (secA (k := k) (f := f) s'))
        rw [nonvanishingLocus_pullbackGlobalSections]
        exact hsy
      rw [map_sum] at hy1
      simp only [map_smul] at hy1
      obtain ⟨i, -, hi⟩ := exists_mem_nonvanishingLocus_of_sum (k := k) (j ≫ f) N Finset.univ _ _ y hy1
      exact ⟨i, hi⟩
  obtain ⟨Φ, G, hΦ, hd, hG, hspec⟩ := exists_family_curve (j ≫ f) hdimY N
    (resLin (f := f) j M a₀) (fun i => resLin (f := f) j M (b i : _)) hbpf hnc
  refine ⟨Φ, G, hΦ, hd, hG, fun a ha hirr => ?_⟩
  obtain ⟨y, hy⟩ := hspec a ha hirr
  refine ⟨j y, ?_⟩
  set s : Stacks.Bertini.globalSections k f M := a₀ + ∑ i, a i • ((b i : W) : Stacks.Bertini.globalSections k f M) with hs
  have hE : resLin (f := f) j M s = resLin (f := f) j M a₀ + ∑ i, a i • resLin (f := f) j M (b i : _) := by
    rw [hs, map_add, map_sum]
    simp only [map_smul]
  have hy' : KLOS.Bertini.zeroLocus N (pullbackGlobalSections j M (secA (k := k) (f := f) s)) = {y} := by
    have : secA (k := k) (f := j ≫ f) (resLin (f := f) j M s) =
        pullbackGlobalSections j M (secA (k := k) (f := f) s) := rfl
    rw [← this, hE]; exact hy
  rw [← compl_nonvanishingLocus_eq M, ← compl_nonvanishingLocus_eq N] at *
  rw [nonvanishingLocus_pullbackGlobalSections] at hy'
  have hr : Set.range j = C := range_redSubι hC.1
  have e1 : C ∩ (Stacks.Ample.nonvanishingLocus M (secA (k := k) (f := f) s))ᶜ =
      j '' (j ⁻¹' (Stacks.Ample.nonvanishingLocus M (secA (k := k) (f := f) s))ᶜ) := by
    rw [Set.image_preimage_eq_inter_range, hr, Set.inter_comm]
  rw [e1]
  rw [Set.preimage_compl, hy']; simp

end KLOS.Link.SLE.Gen

end
