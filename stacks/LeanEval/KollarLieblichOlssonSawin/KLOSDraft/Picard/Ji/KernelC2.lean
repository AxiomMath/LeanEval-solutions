module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Coords
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Linear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PnIso

set_option maxSynthPendingDepth 3

/-!
# Kernel, (c2): dense linear forms from good rational points

Linear-algebra and coordinate bookkeeping for `dense_good_of_admissible` (`Ji/Kernel.lean`): good
rational points of `U ⊆ ℙᵐ` (`neron_specialization_Pn`) give, through homogeneous coordinates
(`dense_cone_of_dense_points`) and a basis `σ` of `V₀`, a dense set of linear forms on `V₀`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Ji

attribute [local instance] MvPolynomial.gradedAlgebra

section Transport

variable {k : Type*} [Field k]

/-- Density pulls back along a linear equivalence. -/
theorem isDenseSet_preimage_equiv {W W' : Type*} [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] (e : W ≃ₗ[k] W') {D : Set W'} (hD : IsDenseSet (k := k) D) :
    IsDenseSet (k := k) (e ⁻¹' D) := by
  intro n b P hP
  obtain ⟨v, hv, h⟩ := hD n (b.map e) P hP
  refine ⟨e.symm v, ?_, ?_⟩
  · simpa using hv
  · simpa using h

end Transport

/-- The standard isomorphism `Pn k m ≅ projectiveSpaceOver m (Spec k)` of `PnIso.lean`
(`projCompare`, which matches the `i`-th coordinate `Xᵢ` of `Proj k[X₀,…,X_m]` with the `i`-th
coordinate of `projectiveSpaceOver`). -/
def pnIso (k : Type u) [Field k] (m : ℕ) :
    Pn k m ≅ projectiveSpaceOver m (Spec (.of k)) :=
  asIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k m)

section Points

variable {k : Type u} [Field k] {m : ℕ}

/-- The generic point lies in every nonempty open of `ℙᵐ`. -/
theorem genericPt_mem_of_nonempty (W : (Pn k m).Opens) (hW : Nonempty W) :
    (genericPt : Pn k m) ∈ W := by
  obtain ⟨x, hx⟩ := hW
  by_contra hg
  have hc : IsClosed ((W : Set (Pn k m))ᶜ) := W.2.isClosed_compl
  obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) _).1 hc
  have hg' : (genericPt : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)) ∈
      ((W : Set (Pn k m))ᶜ) := hg
  have hx' : (x : Pn k m) ∈ ((W : Set (Pn k m))ᶜ) := by
    rw [hs] at hg' ⊢
    intro y hy
    have h0 : y ∈ (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)) :=
      hg' hy
    have h0' := h0
    change y ∈ (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)).toIdeal
      at h0'
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0'
    have : y = 0 := h0'
    subst this
    exact zero_mem _
  exact hx' hx

/-- A rational point of an open `U ⊆ ℙᵐ` is a rational point of `ℙᵐ`. -/
def ratPtOfOpen {U : Scheme.{u}} (j : U ⟶ Pn k m) (u : RatPt (j ≫ Pn.toSpec k m)) :
    RatPt (Pn.toSpec k m) :=
  ⟨u.1 ≫ j, by rw [Category.assoc]; exact u.2⟩

/-- **Dense linear forms from good points.**  If `σ = (σ₀,…,σ_m)` is a basis of `V₀` and
`π : T ⟶ U ⊆ ℙᵐ` is as in `neron_specialization_Pn`, there is a dense set `D` of linear forms on
`V₀` such that for each `φ ∈ D` there are a good rational point `u ∈ U(k)` with homogeneous
coordinates `c₀` such that every `s = Σ lᵢ σᵢ ∈ ker φ` satisfies `Σ lᵢ c₀ᵢ = 0`. -/
theorem exists_dense_forms [Infinite k] [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (hm : 1 ≤ m) {U T : Scheme.{u}} {j : U ⟶ Pn k m} {π : T ⟶ U} (hS : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x)
    {V : Type*} [AddCommGroup V] [Module k V] (V₀ : Submodule k V) (σ : Fin (m + 1) → V)
    (hli : LinearIndependent k σ) (hsp : Submodule.span k (Set.range σ) = V₀) :
    ∃ D : Set (Module.Dual k V₀), IsDenseSet (k := k) D ∧
      ∀ φ ∈ D, ∃ (u : RatPt (j ≫ Pn.toSpec k m)) (c₀ : Fin (m + 1) → k),
        SpecKerTorsion π u.1 ∧ IsCoordsOf c₀ (ratPtOfOpen j u) ∧
        ∀ s : V₀, φ s = 0 → ∃ l : Fin (m + 1) → k,
          (s : V) = ∑ i, l i • σ i ∧ ∑ i, l i * c₀ i = 0 := by
  classical
  subst hsp
  haveI := hS.isOpenImmersion
  obtain ⟨y₀⟩ := hS.nonempty
  set D₀ : Set (RatPt (Pn.toSpec k m)) :=
    {v | ∃ u : RatPt (j ≫ Pn.toSpec k m), SpecKerTorsion π u.1 ∧ v = ratPtOfOpen j u} with hD₀
  have hdense := dense_cone_of_dense_points D₀ (by
    intro W hW
    have hg := genericPt_mem_of_nonempty W hW
    have hr : (genericPt : Pn k m) ∈ Set.range j.base := by
      have := genericPt_mem_of_nonempty (m := m) (j.opensRange) ⟨⟨j.base y₀, y₀, rfl⟩⟩
      exact this
    obtain ⟨y, hy⟩ := hr
    haveI : Nonempty (j ⁻¹ᵁ W) := ⟨⟨y, by
      show j.base y ∈ W
      rw [hy]; exact hg⟩⟩
    obtain ⟨u, hu, hker⟩ := neron_specialization_Pn hk hm hS hPic (j ⁻¹ᵁ W)
    refine ⟨ratPtOfOpen j u, ⟨u, hker, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hu ⟨x, rfl⟩)
  let b := Module.Basis.span hli
  let e : Module.Dual k (Submodule.span k (Set.range σ)) ≃ₗ[k] (Fin (m + 1) → k) :=
    b.dualBasis.equivFun
  refine ⟨e ⁻¹' _, isDenseSet_preimage_equiv e hdense, ?_⟩
  intro φ hφ
  obtain ⟨v, ⟨u, hu, rfl⟩, c₀, hc₀, l₀, hl₀, hφc⟩ := hφ
  refine ⟨u, c₀, hu, hc₀, fun s hs => ⟨fun i => b.repr s i, ?_, ?_⟩⟩
  · have := congrArg Subtype.val (b.sum_repr s)
    simpa [b, Submodule.coe_sum] using this.symm
  · have hφi : ∀ i, φ (b i) = l₀ * c₀ i := by
      intro i
      have := congrFun hφc i
      simpa [e, b] using this
    have h1 : φ s = ∑ i, b.repr s i * (l₀ * c₀ i) := by
      calc φ s = φ (∑ i, b.repr s i • b i) := by rw [b.sum_repr]
        _ = _ := by simp only [map_sum, map_smul, hφi, smul_eq_mul]
    rw [hs] at h1
    have h2 : l₀ * ∑ i, b.repr s i * c₀ i = 0 := by
      rw [Finset.mul_sum, ← h1.symm.trans (by rfl : (0:k) = 0)]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 h2).resolve_left hl₀

end Points

end KLOS.Ji

end
