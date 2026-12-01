module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult9

set_option maxSynthPendingDepth 3

/-!
# Helper facts for the core assembly (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.Asm

universe u v

/-- **EXTERNAL (BPF).**  A `k`-spanning family of sections of a base-point-free invertible module
generates it: if `s = Σ c_i σ_i` does not vanish at `x` then some `σ_i` does not vanish at `x`
(germs: `germ s = Σ r_i germ σ_i`, and `𝔪 · M_x` is a submodule).  Use
`Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem` and
`Stacks.Ample.mem_nonvanishingLocus_iff`. -/
theorem generatesStalks_of_span_basepointfree {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (M : X.Modules) [IsInvertibleModule X M]
    (hM : ∀ x : X, ∃ s : Γ(M, ⊤), x ∈ nonvanishingLocus M s) {ι : Type*}
    (σ : ι → Stacks.Bertini.globalSections k f M) (hσ : Submodule.span k (Set.range σ) = ⊤) :
    Stacks.ProjectiveFromSections.GeneratesStalks (fun i => (σ i : Γ(M, ⊤))) := by
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨s, hs⟩ := hM x
  have hs' : (s : Stacks.Bertini.globalSections k f M) ∈
      Submodule.span k (Set.range σ) := by rw [hσ]; trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := k)
    (M := Stacks.Bertini.globalSections k f M) (v := σ) (x := s)).1 hs'
  classical
  let τ : ι → Γ(M, ⊤) := fun i => σ i
  let r : ι → Γ(X, ⊤) := fun i => Stacks.Bertini.baseRingHom k f (c i)
  have key : ∀ t : Finset ι, nonvanishingLocus M (∑ i ∈ t,
      (r i • τ i)) ⊆
      ⋃ i ∈ t, nonvanishingLocus M (τ i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj]
      refine (nonvanishingLocus_add_subset M _ _).trans (Set.union_subset ?_ ?_)
      · rw [nonvanishingLocus_smul]
        intro y hy
        exact Set.mem_biUnion (Finset.mem_insert_self _ _) hy.2
      · exact ih.trans (Set.iUnion₂_mono' fun i hi => ⟨i, Finset.mem_insert_of_mem hi, subset_rfl⟩)
  have hsum : s = ∑ i ∈ c.support,
      (r i • τ i) := by
    rw [← hc]; rfl
  have := key c.support (hsum ▸ hs)
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, -, hi⟩ := this
  exact ⟨i, (Stacks.NonvanishingOpen.mem_nonvanishingOpen X M (τ i) x).2 hi⟩

/-- **EXTERNAL (PBG).**  Generating sections stay generating after pulling back along a morphism
and transporting along an isomorphism `θ : g^* M ≅ N`.  (See `pullbackTuple` in
`StacksDraft/AlgebraicGeometry/ProjectiveSpaceModuli/Basic.lean` for the pullback step and
`Stacks.SheafOfModules.nonvanishingLocus_sectionsMap` or similar for invariance of the
nonvanishing locus under an isomorphism.) -/
theorem generatesStalks_pullback_iso {Y X : Scheme.{u}} (g : Y ⟶ X) {M : X.Modules}
    [IsInvertibleModule X M] {N : Y.Modules} [IsInvertibleModule Y N]
    (θ : (Scheme.Modules.pullback g).obj M ≅ N) {ι : Type*} (σ : ι → Γ(M, ⊤))
    (hσ : Stacks.ProjectiveFromSections.GeneratesStalks σ) :
    Stacks.ProjectiveFromSections.GeneratesStalks
      (fun i => Scheme.Modules.Hom.app θ.hom ⊤ (pullbackGlobalSections g M (σ i))) := by
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun y => ?_
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks σ hσ (g.base y)
  refine ⟨i, ?_⟩
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, nonvanishingLocus_congr θ]
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen] at hi
  exact Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections g M (σ i) hi

open KLOS.MordellWeil.Height.EmbedMult in
/-- `piece` is a graded family of subgroups of the ring `GR ℒ`. -/
instance instGradedMonoidPiece {X : Scheme.{u}} (ℒ : X.Modules) [IsInvertibleModule X ℒ] :
    SetLike.GradedMonoid (piece ℒ) where
  one_mem := ⟨one0 ℒ, (DirectSum.one_def (fun n : ℕ => Sec ℒ n)).symm⟩
  mul_mem := fun i j x y hx hy => piece_mul_mem ℒ i j x y hx hy

open KLOS.MordellWeil.Height.EmbedMult in
/-- **EXTERNAL (HOM).**  The kernel of the evaluation `P ↦ P(σ)` into the graded ring of sections
is a homogeneous ideal (the components of `P(σ)` sit in different degrees `d·a`, `a ≥ 1`). -/
theorem eval₂_homogeneousComponent_eq_zero {X : Scheme.{u}} (ℒ : X.Modules)
    [IsInvertibleModule X ℒ] {R : Type*} [CommRing R] (φ : R →+* Gam X) {ι : Type*}
    (a : ℕ) (ha : 1 ≤ a) (x : ι → GR ℒ) (hx : ∀ i, x i ∈ piece ℒ a)
    (p : MvPolynomial ι R) (hp : MvPolynomial.eval₂ (alphaHom ℒ φ) x p = 0) (d : ℕ) :
    MvPolynomial.eval₂ (alphaHom ℒ φ) x (MvPolynomial.homogeneousComponent d p) = 0 := by
  classical
  haveI := instGradedMonoidPiece ℒ
  set ψ : ℕ → GR ℒ := fun d =>
    MvPolynomial.eval₂ (alphaHom ℒ φ) x (MvPolynomial.homogeneousComponent d p) with hψ
  have hmem : ∀ d, ψ d ∈ piece ℒ (d • a) := fun d =>
    (MvPolynomial.homogeneousComponent_isHomogeneous d p).eval₂_mem_graded (piece ℒ)
      (fun r => of_mem_piece ℒ 0 _) hx
  choose u hu using fun d => hmem d
  have hsum : ∑ d ∈ Finset.range (p.totalDegree + 1), ψ d = 0 := by
    have e : MvPolynomial.eval₂ (alphaHom ℒ φ) x
        (∑ d ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent d p) =
        ∑ d ∈ Finset.range (p.totalDegree + 1), ψ d :=
      map_sum (MvPolynomial.eval₂Hom (alphaHom ℒ φ) x) _ _
    rw [← e, MvPolynomial.sum_homogeneousComponent, hp]
  by_cases hd : d ∈ Finset.range (p.totalDegree + 1)
  · have h1 := congrArg (fun z : GR ℒ => z (d • a)) hsum
    simp only at h1
    rw [DFinsupp.finset_sum_apply, Finset.sum_eq_single d] at h1
    · have : ψ d = 0 := by
        rw [← hu d] at h1 ⊢
        rw [DirectSum.of_eq_same] at h1
        have h2 : u d = 0 := by simpa using h1
        rw [h2, map_zero]
      exact this
    · intro b _ hb
      rw [← hu b, DirectSum.of_eq_of_ne]
      intro h
      exact hb (by simpa [smul_eq_mul, Nat.mul_left_inj (by omega : a ≠ 0)] using h.symm)
    · intro h; exact absurd hd h
  · have : MvPolynomial.homogeneousComponent d p = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      simp at hd; omega
    show ψ d = 0
    simp only [hψ, this]
    exact MvPolynomial.eval₂_zero _ _

end KLOS.MordellWeil.Height.Asm

end
