module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective

set_option maxSynthPendingDepth 3

/-!
# A closed immersion `X → ℙ^{n-1}_K`: points and topology

For `ι : X ⟶ Proj K[x₀..x_{n-1}]` a closed immersion, every point `y : X` gives a homogeneous prime
`pt ι y ⊆ K[x₀..x_{n-1}]`. The sets `{y | F ∉ pt ι y}` for forms `F` are open and form a basis of the
topology of `X`; the `{y | x_i ∉ pt ι y}` cover `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {K : Type u} [Field K] {n : ℕ}
  (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K))

/-- The homogeneous prime ideal of `K[x₀..x_{n-1}]` corresponding to `ι y`. -/
def pt (y : X) : Ideal (MvPolynomial (Fin n) K) :=
  (ι.base y).asHomogeneousIdeal.toIdeal

instance (y : X) : (pt ι y).IsPrime := (ι.base y).isPrime

variable [IsClosedImmersion ι]

/-- **General lemma.** A specialization `x ⤳ y` in `X` gives an inclusion `pt ι x ≤ pt ι y` of
homogeneous primes. -/
theorem pt_mono {x y : X} (h : x ⤳ y) : pt ι x ≤ pt ι y := by
  have h' : ι.base x ⤳ ι.base y := h.map ι.base.hom.continuous
  rw [specializes_iff_mem_closure] at h'
  exact ((ProjectiveSpectrum.le_iff_mem_closure _ _ _).2 h')

/-- The point `ι η` is a generization of `ι y`: the ideal of `X` is contained in `pt ι y`. -/
theorem pt_generic_le (y : X) : pt ι (genericPoint X) ≤ pt ι y :=
  pt_mono ι (genericPoint_specializes y)

/-- The coordinate hyperplanes do not have a common point. -/
theorem exists_X_notMem_pt (y : X) : ∃ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ∉ pt ι y := by
  by_contra! h
  have htop := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin n) K)
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) ?_
  · have hy : ι.base y ∈ (⊤ : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)).Opens) := trivial
    rw [← htop, TopologicalSpace.Opens.mem_iSup] at hy
    obtain ⟨i, hi⟩ := hy
    exact (Proj.mem_basicOpen _ _ _).1 hi (h i)
  · intro p hp
    have h0 : MvPolynomial.homogeneousComponent 0 p = 0 := by
      rw [← MvPolynomial.decomposition.decompose'_apply]
      exact (HomogeneousIdeal.mem_irrelevant_iff _ p).1 hp
    rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at h0
    have := (MvPolynomial.mem_pow_idealOfVars_iff' 1 p).2 fun x hx => by
      obtain rfl : x = 0 := (Finsupp.degree_eq_zero_iff x).1 (by omega)
      exact h0
    simpa [MvPolynomial.idealOfVars] using this

/-- The sets `{y | F ∉ pt ι y}` for forms `F` of positive degree form a basis of the topology of
`X`. -/
theorem exists_form_basic {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ (m : ℕ) (F : MvPolynomial (Fin n) K), 1 ≤ m ∧ F.IsHomogeneous m ∧ F ∉ pt ι x ∧
      ∀ y : X, F ∉ pt ι y → y ∈ O := by
  obtain ⟨U, hU, rfl⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.1 hO
  obtain ⟨_, ⟨r, rfl⟩, hxr, hrU⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens _).exists_subset_of_mem_open hx hU
  have hxr' : ι.base x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) K) r := hxr
  rw [Proj.basicOpen_eq_iSup_proj, TopologicalSpace.Opens.mem_iSup] at hxr'
  obtain ⟨i, hi⟩ := hxr'
  rw [Proj.mem_basicOpen] at hi
  obtain ⟨j, hj⟩ := exists_X_notMem_pt ι x
  set G := GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin n) K) i r with hG
  have hGh : G.IsHomogeneous i := by
    rw [← MvPolynomial.mem_homogeneousSubmodule, hG, GradedRing.proj_apply]
    exact Submodule.coe_mem _
  refine ⟨i + 1, G * MvPolynomial.X j, by omega, hGh.mul (MvPolynomial.isHomogeneous_X K j),
    fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hi hj, fun y hy => hrU ?_⟩
  have : ι.base y ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) K) r := by
    rw [Proj.basicOpen_eq_iSup_proj, TopologicalSpace.Opens.mem_iSup]
    exact ⟨i, (Proj.mem_basicOpen _ _ _).2 fun hG' => hy (Ideal.mul_mem_right _ _ hG')⟩
  exact this

/-- Every closed set... (sets `{y | F ∉ pt ι y}` are open). -/
theorem isOpen_notMem_pt {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m) :
    IsOpen {y : X | F ∉ pt ι y} :=
  (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) K) F).isOpen.preimage
    ι.base.hom.continuous

end KLOS

end
