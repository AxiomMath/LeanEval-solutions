module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.Immersion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic

set_option maxSynthPendingDepth 3

/-!
# Linear projection `ℙ^{m+1} ∖ {e} ⟶ ℙᵐ`: two facts used for `good_of_quasifinite`

`projUOpen m S ⊆ ℙ^{m+1}_S` is the complement of the point `e = [0:…:0:1]` and `projUMap` the linear
projection from `e` (`KLOSDraft.Bertini.HartshorneProofs.Embed.Immersion`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits KLOS.Bertini.Hartshorne.Embed
  MvPolynomial
open Stacks.AlgebraicGeometry.ProjBaseChange Stacks.ProjectiveSpaceChartRatio
open Stacks.AlgebraicGeometry.ProjPolyChart

universe u

namespace KLOS.Ji.GFD

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

/-! ### Algebra: the homogeneous primes through the centre of projection -/

section Algebra

theorem eq_of_zero_castSucc' {n : ℕ} (ν μ : Fin (n + 1) →₀ ℕ) (h1 : ∀ i : Fin n, ν i.castSucc = 0)
    (h2 : ∀ i : Fin n, μ i.castSucc = 0) (hd : Finsupp.degree ν = Finsupp.degree μ) : ν = μ := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hd
  simp only [h1, h2, Finset.sum_const_zero, zero_add] at hd
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hd
  · simp [h1, h2]

theorem prime_le_span {k : Type*} [Field k] {n : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (n + 1)) k))
    [h𝔭 : 𝔭.IsPrime]
    (hhom : ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) k), f ∈ 𝔭 → homogeneousComponent d f ∈ 𝔭)
    (hlast : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) k) ∉ 𝔭)
    (hX : ∀ i : Fin n, (X i.castSucc : MvPolynomial (Fin (n + 1)) k) ∈ 𝔭) :
    𝔭 ≤ Ideal.span (X '' (Set.range (Fin.castSucc : Fin n → Fin (n + 1))) :
      Set (MvPolynomial (Fin (n + 1)) k)) := by
  have hJ : Ideal.span (X '' (Set.range (Fin.castSucc : Fin n → Fin (n + 1))) :
      Set (MvPolynomial (Fin (n + 1)) k)) ≤ 𝔭 :=
    Ideal.span_le.mpr (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hX i)
  intro f hf
  rw [mem_ideal_span_X_image]
  intro μ hμ
  by_contra hcon
  push Not at hcon
  have hμ0 : ∀ i : Fin n, μ i.castSucc = 0 := fun i => hcon _ ⟨i, rfl⟩
  have hc : f.coeff μ ≠ 0 := mem_support_iff.mp hμ
  obtain ⟨d, hd⟩ : ∃ d, d = Finsupp.degree μ := ⟨_, rfl⟩
  have hh : homogeneousComponent d f ∈ 𝔭 := hhom d f hf
  obtain ⟨g, hg⟩ : ∃ g, g = homogeneousComponent d f - monomial μ (f.coeff μ) := ⟨_, rfl⟩
  have hgJ : g ∈ Ideal.span (X '' (Set.range (Fin.castSucc : Fin n → Fin (n + 1))) :
      Set (MvPolynomial (Fin (n + 1)) k)) := by
    rw [mem_ideal_span_X_image]
    intro ν hν
    by_contra hcon'
    push Not at hcon'
    have hν0 : ∀ i : Fin n, ν i.castSucc = 0 := fun i => hcon' _ ⟨i, rfl⟩
    have hcoef := mem_support_iff.mp hν
    rw [hg, coeff_sub, coeff_homogeneousComponent, coeff_monomial] at hcoef
    by_cases hdeg : Finsupp.degree ν = d
    · by_cases hνμ : μ = ν
      · subst hνμ; simp [hdeg] at hcoef
      · exact hνμ (eq_of_zero_castSucc' ν μ hν0 hμ0 (hdeg.trans hd)).symm
    · simp only [hdeg, if_false, zero_sub, ne_eq, neg_eq_zero] at hcoef
      by_cases hνμ : μ = ν
      · subst hνμ; exact hdeg hd.symm
      · simp [hνμ] at hcoef
  have hmono : monomial μ (f.coeff μ) ∈ 𝔭 := by
    have : monomial μ (f.coeff μ) = homogeneousComponent d f - g := by rw [hg]; ring
    rw [this]
    exact 𝔭.sub_mem hh (hJ hgJ)
  have hμeq : μ = Finsupp.single (Fin.last n) d := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have := congrArg (fun t => t) hd
      rw [hd, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
      simp [hμ0]
    · simp [hμ0, Fin.castSucc_ne_last]
  have hform : (monomial μ (f.coeff μ) : MvPolynomial (Fin (n + 1)) k) =
      C (f.coeff μ) * X (Fin.last n) ^ d := by
    rw [hμeq, X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hform] at hmono
  rcases h𝔭.mem_or_mem hmono with h | h
  · exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have h1 : (1 : MvPolynomial (Fin (n + 1)) k) = C (f.coeff μ)⁻¹ * C (f.coeff μ) := by
        rw [← C_mul, inv_mul_cancel₀ hc, C_1]
      rw [h1]; exact 𝔭.mul_mem_left _ h))
  · exact hlast (h𝔭.mem_of_pow_mem _ h)

end Algebra

/-- The standard chart of `ℙⁿ_k` is the preimage of `D₊(Tᵢ)` under the comparison with the
polynomial model. -/
theorem standardChart_eq_preimage (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceOver.standardChart n (Spec (.of k)) i =
      (polynomialComparison k n).iso.hom ⁻¹ᵁ Proj.basicOpen (polyGrading k n) (MvPolynomial.X i) := by
  unfold projectiveSpaceOver.standardChart
  rw [← polynomialComparison_iso_hom_comp_coordinateProjMap k n, Scheme.Hom.comp_preimage,
    coordinateProjMap_preimage_basicOpen k n i]

variable (k : Type u) [Field k] (m : ℕ)

/-- The centre of projection `e = [0:…:0:1]` is a single point: the complement of
`D₊(T₀) ∪ … ∪ D₊(T_m)` in `ℙ^{m+1}_k` is finite. -/
theorem finite_compl_projUOpen :
    ((projUOpen m (Spec (.of k)) : Set (projectiveSpaceOver (m + 1) (Spec (.of k))))ᶜ).Finite := by
  set e := (polynomialComparison k (m + 1)).iso.hom with he
  -- every point of the complement is sent to the homogeneous prime `(T₀, …, T_m)`
  have key : ∀ z ∈ (projUOpen m (Spec (.of k)) : Set (projectiveSpaceOver (m + 1) (Spec (.of k))))ᶜ,
      (e z).asHomogeneousIdeal.toIdeal =
        Ideal.span (X '' (Set.range (Fin.castSucc : Fin (m + 1) → Fin (m + 1 + 1))) :
          Set (MvPolynomial (Fin (m + 1 + 1)) k)) := by
    intro z hz
    have hz' : z ∉ projUOpen m (Spec (.of k)) := hz
    have hchart : ∀ i, z ∈ projectiveSpaceOver.standardChart (m + 1) (Spec (.of k)) i ↔
        e z ∈ Proj.basicOpen (polyGrading k (m + 1)) (X i) := by
      intro i
      rw [standardChart_eq_preimage k (m + 1) i]; rfl
    have hcov : z ∈ ⨆ i, projectiveSpaceOver.standardChart (m + 1) (Spec (.of k)) i := by
      rw [projectiveSpaceOver.iSup_standardChart]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
    have hnot : ∀ k0 : Fin (m + 1), z ∉ projectiveSpaceOver.standardChart (m + 1) (Spec (.of k))
        (Fin.castSucc k0) := fun k0 hk0 =>
      hz' (TopologicalSpace.Opens.mem_iSup.mpr ⟨k0, hk0⟩)
    have hilast : i = Fin.last (m + 1) := by
      induction i using Fin.lastCases with
      | last => rfl
      | cast k0 => exact absurd hi (hnot k0)
    subst hilast
    set 𝔭 := (e z).asHomogeneousIdeal with h𝔭
    haveI : 𝔭.toIdeal.IsPrime := (e z).isPrime
    have hlast : (X (Fin.last (m + 1)) : MvPolynomial (Fin (m + 1 + 1)) k) ∉ 𝔭.toIdeal :=
      (hchart _).mp hi
    have hX : ∀ i : Fin (m + 1), (X i.castSucc : MvPolynomial (Fin (m + 1 + 1)) k) ∈ 𝔭.toIdeal := by
      intro i
      by_contra hcon
      exact hnot i ((hchart _).mpr hcon)
    have hhom : ∀ (d : ℕ) (f : MvPolynomial (Fin (m + 1 + 1)) k), f ∈ 𝔭.toIdeal →
        homogeneousComponent d f ∈ 𝔭.toIdeal := fun d f hf => by
      have h := 𝔭.isHomogeneous d hf
      have e : ((DirectSum.decompose (polyGrading k (m + 1))) f d : MvPolynomial (Fin (m + 1 + 1)) k) =
          homogeneousComponent d f := MvPolynomial.decomposition.decompose'_apply f d
      rwa [e] at h
    refine le_antisymm (prime_le_span 𝔭.toIdeal hhom hlast hX) ?_
    exact Ideal.span_le.mpr (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hX i)
  have hsub : (projUOpen m (Spec (.of k)) : Set (projectiveSpaceOver (m + 1) (Spec (.of k))))ᶜ.Subsingleton := by
    intro z hz z' hz'
    have h1 := key z hz
    have h2 := key z' hz'
    have : e z = e z' := by
      apply ProjectiveSpectrum.ext
      exact HomogeneousIdeal.ext (h1.trans h2.symm)
    exact e.isOpenEmbedding.injective this
  exact hsub.finite

end KLOS.Ji.GFD

end
