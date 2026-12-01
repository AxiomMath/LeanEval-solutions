module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs

set_option maxSynthPendingDepth 3

/-!
# Homogeneous coordinates on projective space

Coordinate bookkeeping for `ℙᵐ_k = Proj k[X₀,…,Xₘ]` in Ji's argument. The affine chart
`D₊(Xⱼ)` has ring `Away 𝒜 Xⱼ` and `Theta j : k[X] →+* Away 𝒜 Xⱼ` is the dehomogenisation. Rational
points have coordinate vectors (`IsCoordsOf`, `exists_coords`); restricting a polynomial to a line
through a point gives a one-variable polynomial of controlled degree (`exists_poly_line`); and
density of rational points in the cone over the projective space is deduced from density of points.

## Main results
* `KLOS.Ji.chartElt` : a homogeneous element of degree `d` as a section on the chart `D₊(f)`.
* `KLOS.Ji.awayι_mem_basicOpen_iff` : membership in a basic open in terms of `chartElt`.
* `KLOS.Ji.Theta` : the dehomogenisation ring map on the `j`-th chart.
* `KLOS.Ji.IsCoordsOf`, `KLOS.Ji.exists_coords` : coordinate vectors of rational points.
* `KLOS.Ji.exists_poly_line` : restriction of a polynomial to a line through `c₀`.
* `KLOS.Ji.dense_cone_of_dense_points` : density of rational points in the cone from density in projective space.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Ji

attribute [local instance] MvPolynomial.gradedAlgebra

section chart

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The element `a / f ^ d` of the degree-zero localization, for `a` of degree `d`, `f` of degree 1. -/
def chartElt {f : A} (hf : f ∈ 𝒜 1) {d : ℕ} (a : A) (ha : a ∈ 𝒜 d) :
    HomogeneousLocalization.Away 𝒜 f :=
  HomogeneousLocalization.mk
    ⟨d, ⟨a, ha⟩, ⟨f ^ d, by simpa using SetLike.pow_mem_graded d hf⟩, ⟨d, rfl⟩⟩

theorem awayι_mem_basicOpen_iff {f : A} (hf : f ∈ 𝒜 1)
    (q : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))) {d : ℕ} (a : A) (ha : a ∈ 𝒜 d) :
    Proj.awayι 𝒜 f hf one_pos q ∈ (Proj.basicOpen 𝒜 a : Set (AlgebraicGeometry.Proj 𝒜)) ↔
      chartElt 𝒜 hf a ha ∉ q.asIdeal := by
  set z := (Proj.basicOpenIsoSpec 𝒜 f hf one_pos).inv.base q with hz
  have h1 : Proj.awayι 𝒜 f hf one_pos q = (Proj.basicOpen 𝒜 f).ι.base z := rfl
  have h2 : (Proj.basicOpenToSpec 𝒜 f).base z = q := by
    have e := (Proj.basicOpenIsoSpec 𝒜 f hf one_pos).inv_hom_id
    rw [Proj.basicOpenIsoSpec_hom] at e
    exact congrArg (fun g => g.base q) e
  have h3 : (Proj.basicOpenToSpec 𝒜 f).base z =
      (ProjectiveSpectrum.Proj.toSpec 𝒜 f).base z := rfl
  have h4 := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜
    (f := f) z
    ⟨d, ⟨a, ha⟩, ⟨f ^ d, by simpa using SetLike.pow_mem_graded d hf⟩, ⟨d, rfl⟩⟩
  rw [← h3, h2] at h4
  rw [h1]
  exact not_congr h4.symm

end chart

section scale

open MvPolynomial in
theorem eval₂_scale {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*} [Fintype σ]
    (g : R →+* S) (x : σ → S) (s : S) {d : ℕ} {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) :
    eval₂ g (fun i => s * x i) P = s ^ d * eval₂ g x P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ i, e i = d := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

end scale

section theta

open MvPolynomial HomogeneousLocalization

variable {k : Type u} [Field k] {m : ℕ}

local notation "𝒜" => homogeneousSubmodule (Fin (m + 1)) k
local notation "AA" => MvPolynomial (Fin (m + 1)) k

theorem X_mem (j : Fin (m + 1)) : (X j : AA) ∈ 𝒜 1 := by
  rw [mem_homogeneousSubmodule]; exact isHomogeneous_X k j

/-- The ring map `k → (k[X]_{(X_j)})₀`. -/
def rK (j : Fin (m + 1)) : k →+* Away 𝒜 (X j : AA) :=
  (fromZeroRingHom 𝒜 (Submonoid.powers (X j : AA))).comp (algebraMap k (𝒜 0))

/-- The element `X_i / X_j` of the chart. -/
def gElt (j i : Fin (m + 1)) : Away 𝒜 (X j : AA) := chartElt 𝒜 (X_mem j) (X i) (X_mem i)

/-- The ring map sending `X_i ↦ X_i / X_j`. -/
def Theta (j : Fin (m + 1)) : AA →+* Away 𝒜 (X j : AA) := eval₂Hom (rK j) (gElt j)

theorem Theta_eq (j : Fin (m + 1)) {d : ℕ} (P : AA) (hP : P ∈ 𝒜 d) :
    Theta j P = chartElt 𝒜 (X_mem j) P hP := by
  apply HomogeneousLocalization.val_injective
  have hP' : P.IsHomogeneous d := by rwa [← mem_homogeneousSubmodule]
  set L := Localization (Submonoid.powers (X j : AA))
  let ι : AA →+* L := algebraMap AA L
  let s : L := Localization.mk 1 ⟨X j, Submonoid.mem_powers _⟩
  have hmk : ∀ (a : AA) (n : ℕ) (hn : X j ^ n ∈ Submonoid.powers (X j : AA)),
      (Localization.mk a ⟨X j ^ n, hn⟩ : L) = s ^ n * ι a := by
    intro a n hn
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    congr 1
    have : s = IsLocalization.mk' L (1 : AA) ⟨X j, Submonoid.mem_powers _⟩ := by
      simp only [s]; rw [Localization.mk_eq_mk']
    rw [this, ← IsLocalization.mk'_pow, one_pow]
    rfl
  have e1 : (Theta j P).val = eval₂ ((algebraMap _ L).comp (rK j)) (fun i => (gElt j i).val) P :=
    eval₂_comp_left (algebraMap (Away 𝒜 (X j : AA)) L) (rK j) (gElt j) P
  have e2 : ∀ i, (gElt j i).val = s ^ 1 * ι (X i) := fun i => hmk _ 1 _
  have e3 : (algebraMap (Away 𝒜 (X j : AA)) L).comp (rK j) = ι.comp C := by
    ext a
    change Localization.mk (algebraMap k AA a) 1 = algebraMap AA L (C a)
    rw [← Localization.mk_one_eq_algebraMap]
    rfl

  have e4 : (chartElt 𝒜 (X_mem j) P hP).val = s ^ d * ι P := hmk _ _ _
  have e5 : eval₂ (ι.comp C) (fun i => ι (X i)) P = ι P := by
    have := eval₂_comp_left ι (C : k →+* AA) X P
    rw [eval₂_eta] at this
    exact this.symm
  rw [e1, e4]
  simp only [e2, pow_one]
  rw [e3, eval₂_scale _ _ s hP', e5]

end theta


section main

open MvPolynomial

variable {k : Type u} [Field k] {m : ℕ}

local notation "𝒜" => homogeneousSubmodule (Fin (m + 1)) k
local notation "AA" => MvPolynomial (Fin (m + 1)) k

theorem irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range (X : Fin (m + 1) → AA)) := by
  intro z hz
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro e he
  have h0 : GradedRing.proj 𝒜 0 z = 0 := (HomogeneousIdeal.mem_irrelevant_iff _ _).1 hz
  have h1 : homogeneousComponent 0 z = 0 := by
    rw [← h0, GradedRing.proj_apply, ← decomposition.decompose'_apply z 0]
    rfl
  have : e ≠ 0 := by
    rintro rfl
    apply mem_support_iff.1 he
    have := congrArg ((fun p : MvPolynomial _ _ => p.coeff 0)) h1
    simpa [coeff_homogeneousComponent] using this
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 this
  exact ⟨i, trivial, hi⟩

/-- `c` are homogeneous coordinates of the rational point `u` of `ℙᵐ_k`: for every homogeneous
polynomial `P`, the point `u` lies in the basic open `D₊(P)` iff `P(c) ≠ 0`. -/
def IsCoordsOf (c : Fin (m + 1) → k) (u : RatPt (Pn.toSpec k m)) : Prop :=
  ∀ (d : ℕ) (P : homogeneousSubmodule (Fin (m + 1)) k d),
    Set.range u.1.base ⊆
        (Proj.basicOpen (homogeneousSubmodule (Fin (m + 1)) k) (P : AA) : Set (Pn k m)) ↔
      eval c (P : AA) ≠ 0

theorem exists_coords (u : RatPt (Pn.toSpec k m)) : ∃ c : Fin (m + 1) → k, c ≠ 0 ∧ IsCoordsOf c u := by
  classical
  let y : Spec (CommRingCat.of k) := default
  have hrange : ∀ S : Set (Pn k m), Set.range u.1.base ⊆ S ↔ u.1.base y ∈ S := by
    intro S
    refine ⟨fun h => h ⟨y, rfl⟩, ?_⟩
    rintro h _ ⟨z, rfl⟩
    rw [Subsingleton.elim z y]
    exact h
  obtain ⟨j, hj⟩ : ∃ j, u.1.base y ∈ (Proj.basicOpen 𝒜 (X j : AA) : Set (Pn k m)) := by
    have := Proj.iSup_basicOpen_eq_top 𝒜 (X : Fin (m + 1) → AA) irrelevant_le_span_X
    have hx' : u.1.base y ∈ (⊤ : (Pn k m).Opens) := trivial
    rw [← this] at hx'
    simpa [TopologicalSpace.Opens.mem_iSup] using hx'
  have hf := X_mem (k := k) j
  have hsub : Set.range u.1.base ⊆ Set.range (Proj.awayι 𝒜 (X j : AA) hf one_pos).base := by
    have := congrArg (fun U : (Pn k m).Opens => (U : Set (Pn k m)))
      (Proj.opensRange_awayι 𝒜 (X j : AA) hf one_pos)
    simp only [Scheme.Hom.coe_opensRange] at this
    rw [this, hrange]
    exact hj
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift (Proj.awayι 𝒜 (X j : AA) hf one_pos) u.1 hsub)
  have hfac : Spec.map φ ≫ Proj.awayι 𝒜 (X j : AA) hf one_pos = u.1 := by
    rw [hφ]; exact IsOpenImmersion.lift_fac _ _ _
  have hsec : ∀ a : k, φ.hom (rK j a) = a := by
    have h := u.2
    rw [← hfac] at h
    unfold Pn.toSpec KLOS.LeanEvalDefs.projToSpec at h
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc 𝒜 (X j : AA) hf one_pos,
      ← Spec.map_comp, ← Spec.map_comp] at h
    have h2 := Spec.map_injective (h.trans (Spec.map_id _).symm)
    intro a
    exact congrArg (fun f => f.hom a) h2
  have key : ∀ (d : ℕ) (P : AA) (hP : P ∈ 𝒜 d),
      φ.hom (chartElt 𝒜 hf P hP) = eval (fun i => φ.hom (gElt j i)) P := by
    intro d P hP
    rw [← Theta_eq j P hP, Theta, coe_eval₂Hom, eval₂_comp_left]
    have : φ.hom.comp (rK j) = RingHom.id k := RingHom.ext hsec
    rw [this]
    rfl
  have hiff : ∀ (d : ℕ) (P : AA) (hP : P ∈ 𝒜 d),
      u.1.base y ∈ (Proj.basicOpen 𝒜 P : Set (Pn k m)) ↔ φ.hom (chartElt 𝒜 hf P hP) ≠ 0 := by
    intro d P hP
    have h1 : u.1.base y = (Proj.awayι 𝒜 (X j : AA) hf one_pos).base ((Spec.map φ).base y) := by
      rw [← hfac]; rfl
    rw [h1]
    refine (awayι_mem_basicOpen_iff 𝒜 hf _ P hP).trans ?_
    have hy : y.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ y.asIdeal y.isPrime
    change _ ∉ Ideal.comap φ.hom y.asIdeal ↔ _
    rw [Ideal.mem_comap, hy, Ideal.mem_bot]
  have hcoords : IsCoordsOf (fun i => φ.hom (gElt j i)) u := by
    intro d P
    rw [hrange, hiff d P P.2, key d P P.2]
  refine ⟨_, ?_, hcoords⟩
  intro h0
  have := (hcoords 1 ⟨X j, X_mem j⟩).1 ((hrange _).2 hj)
  exact this (by simpa using congrFun h0 j)

/-- The generic point of `ℙᵐ_k`. -/
def genericPt : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]; exact inferInstance
  not_irrelevant_le h := by
    have h1 : (X 0 : AA) ∈ (HomogeneousIdeal.irrelevant 𝒜) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      have : (X 0 : AA) ∈ 𝒜 1 := X_mem 0
      exact DirectSum.decompose_of_mem_ne 𝒜 this (by norm_num)
    have h2 : (X 0 : AA) ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h h1
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h2
    exact X_ne_zero (0 : Fin (m + 1)) h2

/-- Evaluation of a polynomial along a line `λ • c₀` is a polynomial in `λ`. -/
theorem exists_poly_line (c₀ : Fin (m + 1) → k) (Q : AA) (d : ℕ) (hd : homogeneousComponent d Q ≠ 0)
    (hd' : eval c₀ (homogeneousComponent d Q) ≠ 0) :
    ∃ F : Polynomial k, F.coeff d ≠ 0 ∧ ∀ l : k, F.eval l = eval (l • c₀) Q := by
  classical
  refine ⟨∑ e ∈ Finset.range (Q.totalDegree + 1),
    Polynomial.C (eval c₀ (homogeneousComponent e Q)) * Polynomial.X ^ e, ?_, ?_⟩
  · have hdm : d ∈ Finset.range (Q.totalDegree + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra hlt
      exact hd (homogeneousComponent_eq_zero _ _ (by omega))
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single d]
    · simpa using hd'
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hdm h
  · intro l
    conv_rhs => rw [← sum_homogeneousComponent Q]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, _root_.map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := eval₂_scale (RingHom.id k) c₀ l (homogeneousComponent_isHomogeneous e Q)
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom] at this ⊢
    rw [mul_comm]
    exact this.symm

theorem dense_cone_of_dense_points [Infinite k] (D₀ : Set (RatPt (Pn.toSpec k m)))
    (hD₀ : ∀ W : (Pn k m).Opens, Nonempty W → ∃ u ∈ D₀, Set.range u.1.base ⊆ (W : Set (Pn k m))) :
    IsDenseSet (k := k)
      {c : Fin (m + 1) → k | ∃ u ∈ D₀, ∃ c₀, IsCoordsOf c₀ u ∧ ∃ l : k, l ≠ 0 ∧ c = l • c₀} := by
  classical
  intro n b Q hQ
  obtain ⟨Q', hQ', hQQ'⟩ := KLOS.Lsim.exists_poly_of_basis (Pi.basisFun k (Fin (m + 1))) b Q hQ
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d Q' ≠ 0 := by
    by_contra! h
    apply hQ'
    rw [← sum_homogeneousComponent Q']
    exact Finset.sum_eq_zero fun e _ => h e
  set R := homogeneousComponent d Q' with hR
  have hRmem : R ∈ 𝒜 d := homogeneousComponent_mem d Q'
  have hW : Nonempty (Proj.basicOpen 𝒜 R) := ⟨⟨genericPt, show R ∉ (⊥ : HomogeneousIdeal 𝒜) from fun h => by
    have h' : R ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h'
    exact hd h'⟩⟩
  obtain ⟨u, hu, hsub⟩ := hD₀ _ hW
  obtain ⟨c₀, hc₀, hcoords⟩ := exists_coords u
  have hR0 : eval c₀ R ≠ 0 := (hcoords d ⟨R, hRmem⟩).1 hsub
  obtain ⟨F, hF, hFeval⟩ := exists_poly_line c₀ Q' d hd hR0
  have hFX : F * Polynomial.X ≠ 0 := mul_ne_zero (fun h => hF (by simp [h])) Polynomial.X_ne_zero
  obtain ⟨l, hl⟩ : ∃ l : k, (F * Polynomial.X).eval l ≠ 0 := by
    by_contra! h
    exact hFX (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun x : k => x) Function.injective_id h))
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hl
  refine ⟨l • c₀, ⟨u, hu, c₀, hcoords, l, right_ne_zero_of_mul hl, rfl⟩, ?_⟩
  rw [← hQQ']
  have hb : ⇑((Pi.basisFun k (Fin (m + 1))).repr (l • c₀)) = l • c₀ := by
    ext i; simp
  rw [hb, ← hFeval]
  exact left_ne_zero_of_mul hl

end main


end KLOS.Ji
end
