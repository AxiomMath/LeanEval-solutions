module

public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ProjectiveChart

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The `(c₁, c₂)`-pencil of short-interval fibres (Sawin–Shusterman, §2)

For `f, g ∈ k[T]`, `t ∈ ℕ` and `c = (c₁, c₂) ∈ k²` the fibre `U_c = {h ∈ 𝔸^t : c₁ f + h + c₂ T^t` prime to
`g}` carries the Kummer double cover of `N(c₁ f + h + c₂ T^t)`. This file contains

* the pointwise combinatorics: the good locus `B°` of parameters for which the boundary of `U_c` in `ℙ^t`
  is a simple normal crossings divisor (Lemma 2.4), the `𝔾_m`-scaling (Lemma 2.2) and the fact that
  `(0, 1)` is good (the monic interval);
* the family as a scheme over `B = Spec k[c₁, c₂]`: `pencilBase`, `pencilAffine`, `pencilProj`, the norm form
  and the Kummer cover `pencilCover` (reusing `ChowlaDraft.QuadraticCover`);
* the data `PencilCompactification` of a proper compactification (`ℙ^t × B` in the paper; any
  compactification will do).
-/

@[expose] public noncomputable section

open Polynomial CategoryTheory AlgebraicGeometry

namespace ChowlaDraft.Pencil

section Pointwise

variable {k : Type*} [Field k] [DecidableEq k]

/-- The polynomial `c₁ f + h + c₂ T^t` of the pencil. -/
def pencilElt (f : k[X]) (t : ℕ) (c : k × k) (h : k[X]) : k[X] :=
  C c.1 * f + h + C c.2 * Polynomial.X ^ t

/-- `h` is bad for the parameter `c`: the gcd of `c₁ f + h + c₂ T^t` and `g` has degree `> t`. -/
def IsBadHom (f g : k[X]) (t : ℕ) (c : k × k) (h : k[X]) : Prop :=
  t < (EuclideanDomain.gcd (pencilElt f t c h) g).natDegree

/-- A parameter `c` is bad if some `h` of degree `< t` is bad (Lemma 2.4: the boundary of `U_c` fails to be
simple normal crossings exactly then). -/
def IsBadParam (f g : k[X]) (t : ℕ) (c : k × k) : Prop :=
  ∃ h : k[X], h.degree < t ∧ IsBadHom f g t c h

/-- The good locus `B° ⊂ k² ∖ {0}`. -/
def goodLocus (f g : k[X]) (t : ℕ) : Set (k × k) :=
  {c | c ≠ 0 ∧ ¬ IsBadParam f g t c}

lemma pencilElt_smul (f : k[X]) (t : ℕ) (l : k) (c : k × k) (h : k[X]) :
    pencilElt f t (l • c) (C l * h) = C l * pencilElt f t c h := by
  simp [pencilElt, mul_add, mul_assoc, mul_left_comm]

/-- Scaling a polynomial by a nonzero constant does not change the degree of its gcd with `g`. -/
lemma natDegree_gcd_C_mul {g : k[X]} (hg : g ≠ 0) {l : k} (hl : l ≠ 0) (a : k[X]) :
    (EuclideanDomain.gcd (C l * a) g).natDegree = (EuclideanDomain.gcd a g).natDegree := by
  have hu : IsUnit (C l) := (Polynomial.isUnit_C).2 hl.isUnit
  have h1 : EuclideanDomain.gcd (C l * a) g ∣ EuclideanDomain.gcd a g := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    exact (hu.dvd_mul_left).1 (EuclideanDomain.gcd_dvd_left _ _)
  have h2 : EuclideanDomain.gcd a g ∣ EuclideanDomain.gcd (C l * a) g :=
    EuclideanDomain.dvd_gcd ((EuclideanDomain.gcd_dvd_left _ _).mul_left _)
      (EuclideanDomain.gcd_dvd_right _ _)
  have hg1 : EuclideanDomain.gcd a g ≠ 0 := fun h =>
    hg (zero_dvd_iff.1 (h ▸ EuclideanDomain.gcd_dvd_right a g))
  have hg2 : EuclideanDomain.gcd (C l * a) g ≠ 0 := fun h =>
    hg (zero_dvd_iff.1 (h ▸ EuclideanDomain.gcd_dvd_right (C l * a) g))
  exact le_antisymm (natDegree_le_of_dvd h1 hg1) (natDegree_le_of_dvd h2 hg2)

/-- **Lemma 2.2 (good locus is `𝔾_m`-stable).** -/
lemma smul_mem_goodLocus {f g : k[X]} {t : ℕ} (hg : g ≠ 0) {l : k} (hl : l ≠ 0) {c : k × k}
    (hc : c ∈ goodLocus f g t) : l • c ∈ goodLocus f g t := by
  refine ⟨?_, ?_⟩
  · intro h0
    exact hc.1 (by simpa [hl] using h0)
  · rintro ⟨h, hh, hbad⟩
    refine hc.2 ⟨C l⁻¹ * h, ?_, ?_⟩
    · rw [degree_C_mul (inv_ne_zero hl)]; exact hh
    · unfold IsBadHom at hbad ⊢
      have e := pencilElt_smul f t l⁻¹ (l • c) h
      rw [smul_smul, inv_mul_cancel₀ hl, one_smul] at e
      rw [e, natDegree_gcd_C_mul hg (inv_ne_zero hl)]
      exact hbad

/-- The monic interval `(c₁, c₂) = (0, 1)` is good: `gcd(T^t + h, g)` divides a monic polynomial of degree `t`. -/
lemma zero_one_mem_goodLocus (f g : k[X]) (t : ℕ) : ((0 : k), (1 : k)) ∈ goodLocus f g t := by
  refine ⟨by simp, ?_⟩
  rintro ⟨h, hh, hbad⟩
  unfold IsBadHom at hbad
  have hm : (pencilElt f t ((0 : k), (1 : k)) h).Monic := by
    have : pencilElt f t ((0 : k), (1 : k)) h = Polynomial.X ^ t + h := by
      simp [pencilElt, add_comm]
    rw [this]; exact monic_X_pow_add (by simpa using hh)
  have hdeg : (pencilElt f t ((0 : k), (1 : k)) h).natDegree = t := by
    have : pencilElt f t ((0 : k), (1 : k)) h = Polynomial.X ^ t + h := by
      simp [pencilElt, add_comm]
    rw [this, natDegree_add_eq_left_of_degree_lt (by simpa using hh)]; simp
  have := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (pencilElt f t ((0 : k), (1 : k)) h) g)
    hm.ne_zero
  omega

/-- `D` divides some pencil element `c₁ f + h + c₂ T^t` with `deg h < t`. -/
def PencilDvd (f : k[X]) (t : ℕ) (D : k[X]) (c : k × k) : Prop :=
  ∃ h : k[X], h.degree < t ∧ D ∣ pencilElt f t c h

lemma finite_monic_dvd {g : k[X]} (hg : g ≠ 0) : {D : k[X] | D.Monic ∧ D ∣ g}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.normalizedFactors g).powerset.toFinset.image
    Multiset.prod).finite_toSet.subset ?_
  rintro D ⟨hm, hd⟩
  have hD0 := hm.ne_zero
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset,
    Multiset.mem_powerset]
  refine ⟨_, (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hD0 hg).1 hd, ?_⟩
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hD0]
  exact hm.normalize_eq_self

/-- The set of `c` with `D ∣ c₁ f + h + c₂ T^t` (`deg h < t`) is contained in a line when `deg D > t`. -/
lemma pencilDvd_det {f : k[X]} {t : ℕ} {D : k[X]} (hD : t < D.natDegree) {c c' : k × k}
    (hc : PencilDvd f t D c) (hc' : PencilDvd f t D c') : c.1 * c'.2 = c'.1 * c.2 := by
  obtain ⟨h, hh, hd⟩ := hc
  obtain ⟨h', hh', hd'⟩ := hc'
  by_contra hne
  set e := c.1 * c'.2 - c'.1 * c.2 with he
  have he0 : e ≠ 0 := sub_ne_zero.2 hne
  set r := C c.1 * h' - C c'.1 * h with hr
  have hdiv : D ∣ C e * Polynomial.X ^ t + r := by
    have : C e * Polynomial.X ^ t + r = C c.1 * pencilElt f t c' h' - C c'.1 * pencilElt f t c h := by
      simp only [hr, he, pencilElt, map_sub, map_mul]; ring
    rw [this]
    exact (hd'.mul_left _).sub (hd.mul_left _)
  have hC : ∀ (a : k) (p : k[X]), (C a * p).degree ≤ p.degree := by
    intro a p
    by_cases ha : a = 0
    · simp [ha]
    · rw [degree_C_mul ha]
  have hrd : r.degree < t := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (hC _ _) hh'
    · exact lt_of_le_of_lt (hC _ _) hh
  have hdeg : (C e * Polynomial.X ^ t).degree = (t : WithBot ℕ) := by
    rw [degree_C_mul_X_pow t he0]
  have hnd : (C e * Polynomial.X ^ t + r).natDegree = t := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [hdeg]; exact hrd)]
    exact natDegree_C_mul_X_pow t e he0
  have hne0 : C e * Polynomial.X ^ t + r ≠ 0 := by
    intro h0
    have h1 : C e * Polynomial.X ^ t = -r := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg degree h1
    rw [hdeg, degree_neg] at h2
    rw [← h2] at hrd
    exact lt_irrefl _ hrd
  have := natDegree_le_of_dvd hdiv hne0
  omega

lemma pencilDvd_smul {f : k[X]} {t : ℕ} {D : k[X]} {c : k × k} {l : k} (hl : l ≠ 0)
    (hc : PencilDvd f t D c) : PencilDvd f t D (l • c) := by
  obtain ⟨h, hh, hd⟩ := hc
  refine ⟨C l * h, ?_, ?_⟩
  · rw [degree_C_mul hl]; exact hh
  · rw [pencilElt_smul]; exact hd.mul_left _

lemma exists_smul_of_det {c v : k × k} (hv : v ≠ 0) (hdet : c.1 * v.2 = v.1 * c.2) :
    ∃ μ : k, c = μ • v := by
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    refine ⟨c.2 / v.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
      rw [h1, zero_mul] at hdet
      exact (mul_eq_zero.1 hdet).resolve_right h2
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  · refine ⟨c.1 / v.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h1]; linear_combination (-1 : k) * hdet

/-- **Lemma 2.4 (finiteness of bad lines)**: the bad parameters form a finite union of lines through
the origin; hence `B°` is a nonempty Zariski open of `k² ∖ 0`.  Linear algebra only (sub-task). -/
theorem exists_finset_lines_goodLocus (f : k[X]) {g : k[X]} (hg : g ≠ 0) (t : ℕ) :
    ∃ s : Finset (k × k), ∀ c : k × k, c ≠ 0 →
      (c ∈ goodLocus f g t ↔ ∀ v ∈ s, ∀ μ : k, c ≠ μ • v) := by
  classical
  let S : Set k[X] := {D | D.Monic ∧ D ∣ g ∧ t < D.natDegree}
  have hS : S.Finite := (finite_monic_dvd hg).subset fun D hD => ⟨hD.1, hD.2.1⟩
  let v : k[X] → k × k := fun D =>
    if hx : ∃ c, PencilDvd f t D c ∧ c ≠ 0 then hx.choose else 0
  refine ⟨hS.toFinset.image v, fun c hc => ?_⟩
  have key : ∀ D ∈ S, PencilDvd f t D c ↔ ∃ μ : k, c = μ • v D := by
    intro D hD
    constructor
    · intro hcD
      have hx : ∃ c, PencilDvd f t D c ∧ c ≠ 0 := ⟨c, hcD, hc⟩
      have hv := hx.choose_spec
      have : v D = hx.choose := dif_pos hx
      rw [this]
      exact exists_smul_of_det hv.2 (pencilDvd_det hD.2.2 hcD hv.1)
    · rintro ⟨μ, rfl⟩
      have hμ : μ ≠ 0 := by rintro rfl; simp at hc
      have hv0 : v D ≠ 0 := by
        intro h0; rw [h0] at hc; simp at hc
      have hx : ∃ c, PencilDvd f t D c ∧ c ≠ 0 := by
        by_contra hn
        exact hv0 (by simp only [v, dif_neg hn])
      have : v D = hx.choose := dif_pos hx
      rw [this]
      exact pencilDvd_smul hμ hx.choose_spec.1
  have bad : IsBadParam f g t c ↔ ∃ D ∈ S, PencilDvd f t D c := by
    constructor
    · rintro ⟨h, hh, hb⟩
      set G := EuclideanDomain.gcd (pencilElt f t c h) g with hG
      have hG0 : G ≠ 0 := fun h0 =>
        hg (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right (pencilElt f t c h) g))
      have hu : IsUnit (C G.leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hG0)).isUnit
      have hdiv : G * C G.leadingCoeff⁻¹ ∣ G := hu.mul_right_dvd.2 dvd_rfl
      refine ⟨G * C G.leadingCoeff⁻¹, ⟨monic_mul_leadingCoeff_inv hG0, ?_, ?_⟩, h, hh, ?_⟩
      · exact hdiv.trans (EuclideanDomain.gcd_dvd_right _ _)
      · rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hG0))]; exact hb
      · exact hdiv.trans (EuclideanDomain.gcd_dvd_left _ _)
    · rintro ⟨D, ⟨hm, hdg, hdt⟩, h, hh, hd⟩
      refine ⟨h, hh, ?_⟩
      unfold IsBadHom
      have hG0 : EuclideanDomain.gcd (pencilElt f t c h) g ≠ 0 := fun h0 =>
        hg (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right (pencilElt f t c h) g))
      have := natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hd hdg) hG0
      omega
  rw [goodLocus, Set.mem_setOf_eq, bad]
  simp only [hc, ne_eq, not_false_eq_true, true_and, not_exists, not_and, Finset.mem_image,
    Set.Finite.mem_toFinset, forall_exists_index]
  constructor
  · rintro H _ D ⟨hD, rfl⟩ μ hμ
    exact H D hD ((key D hD).2 ⟨μ, hμ⟩)
  · intro H D hD hP
    obtain ⟨μ, hμ⟩ := (key D hD).1 hP
    exact H _ D ⟨hD, rfl⟩ μ hμ

end Pointwise

section Scaling

variable {k : Type*} [Field k] [DecidableEq k]

/-- The norm `N(c₁ f + h + c₂ T^t)` of the pencil element in `k[T]/(g)`, at a `k`-point `(c, h)`. -/
def normAt (f g : k[X]) (t : ℕ) (c : k × k) (h : k[X]) : k :=
  Algebra.norm k (AdjoinRoot.mk g (pencilElt f t c h))

/-- **Lemma 2.2 at the level of norms**: the `𝔾_m`-action `(c, h) ↦ (λ c, λ h)` multiplies the norm by
`λ ^ deg g`, so the Kummer sheaf of `N` is twisted by the constant Kummer sheaf of `λ ^ deg g`
(constant twist; used by LOC for the conical local model). -/
lemma normAt_smul {g : k[X]} (hg : g.Monic) (f : k[X]) (t : ℕ) (l : k) (c : k × k) (h : k[X]) :
    normAt f g t (l • c) (C l * h) = l ^ g.natDegree * normAt f g t c h := by
  unfold normAt
  rw [pencilElt_smul, map_mul, map_mul]
  have e : AdjoinRoot.mk g (C l) = algebraMap k (AdjoinRoot g) l := rfl
  rw [e, Algebra.norm_algebraMap]
  haveI := hg.free_quotient
  congr 2
  exact (AdjoinRoot.powerBasis' hg).finrank.trans (by simp)

end Scaling

section Scheme

universe u

variable (k : Type u) [Field k] (f g : k[X]) (t : ℕ)

/-- The ring `k[c₁, c₂]` of the base `B = 𝔸²`. -/
abbrev BaseRing := MvPolynomial (Fin 2) k

/-- The ring `k[c₁, c₂][h₀, …, h_{t-1}]` of the affine space `𝔸^t × 𝔸²`. -/
abbrev FibreRing := MvPolynomial (Fin t) (BaseRing k)

/-- The pencil element `c₁ f + c₂ T^t` over the base ring. -/
def pencilBaseElt : (BaseRing k)[X] :=
  C (MvPolynomial.X 0) * f.map (algebraMap k (BaseRing k)) +
    C (MvPolynomial.X 1) * Polynomial.X ^ t

/-- The norm form `N(c₁ f + h + c₂ T^t)` as a polynomial in `(c, h)`: the determinant of multiplication
by the pencil element on `k[c][T]/(g)`. (By `eval_intervalNormPoly`, it is the pointwise `normAt`.) -/
def pencilNorm : FibreRing k t :=
  ChowlaAndTwinPrimeOverFqT.intervalNormPoly (g.map (algebraMap k (BaseRing k))) (pencilBaseElt k f t) t

/-- The coordinate ring of the open `𝒰 ⊂ 𝔸^t × 𝔸²`: `N ≠ 0` (affine part of the family). -/
abbrev AffineRing := Localization.Away (pencilNorm k f g t)

/-- The base `B = 𝔸² = Spec k[c₁, c₂]` of the pencil. -/
abbrev pencilBase : Scheme.{u} := Spec (CommRingCat.of (BaseRing k))

/-- The affine total space `𝒰 = {(h, c) : N(c₁ f + h + c₂ T^t) ≠ 0}` (the open part of the family). -/
abbrev pencilAffine : Scheme.{u} := Spec (CommRingCat.of (AffineRing k f g t))

/-- The structure morphism `𝒰 → B`. -/
def pencilProj : pencilAffine k f g t ⟶ pencilBase k :=
  Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (AffineRing k f g t)))

lemma isUnit_pencilNorm : IsUnit (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t)) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_two (h2 : (2 : k) ≠ 0) : IsUnit (2 : AffineRing k f g t) := by
  have : IsUnit (2 : k) := h2.isUnit
  have := this.map (algebraMap k (AffineRing k f g t))
  rwa [map_ofNat] at this

/-- **The Kummer double cover** `Y² = N(c₁ f + h + c₂ T^t)` of `𝒰`, i.e. the quadratic Kummer sheaf `L`
(via `ChowlaDraft.QuadraticCover`). -/
def pencilCover (h2 : (2 : k) ≠ 0) :=
  QuadraticCover.cover (algebraMap (FibreRing k t) (AffineRing k f g t) (pencilNorm k f g t))
    (isUnit_two k f g t h2) (isUnit_pencilNorm k f g t)

/-- The homogenization of the norm form: the norm of `x₀ (c₁ f + c₂ T^t) + ∑_{i<t} x_{i+1} T^i` in
`k[c][T]/(g)`, a homogeneous form of degree `deg g` in `x₀, …, x_t` over `k[c₁, c₂]`. -/
def pencilNormHom : MvPolynomial (Fin (t + 1)) (BaseRing k) :=
  Matrix.det (Matrix.of fun (i j : Fin g.natDegree) =>
    MvPolynomial.X 0 * MvPolynomial.C
      (((pencilBaseElt k f t * Polynomial.X ^ (j : ℕ)) %ₘ (g.map (algebraMap k (BaseRing k)))).coeff i) +
    ∑ l : Fin t, MvPolynomial.X l.succ * MvPolynomial.C
      ((Polynomial.X ^ ((l : ℕ) + j) %ₘ (g.map (algebraMap k (BaseRing k)))).coeff i))

/-- The homogeneous coordinate ring `k[c₁, c₂][x₀, …, x_t]` of `ℙ^t_B`, graded by total degree. -/
abbrev projGrading : ℕ → Submodule (BaseRing k) (MvPolynomial (Fin (t + 1)) (BaseRing k)) :=
  MvPolynomial.homogeneousSubmodule (Fin (t + 1)) (BaseRing k)

instance instGradedRingProjGrading : GradedRing (projGrading k t) :=
  MvPolynomial.gradedAlgebra

/-- The projective space `ℙ^t_B = Proj k[c₁, c₂][x₀, …, x_t]`. -/
abbrev projectiveSpace : Scheme.{u} := Proj (projGrading k t)

/-- **The affine chart** `D₊(x₀) = Spec k[c][h] ⊂ ℙ^t_B` (`h_i = x_{i+1}/x₀`). -/
def chartAffine : Spec (CommRingCat.of (FibreRing k t)) ⟶ Proj (projGrading k t) :=
  Spec.map (CommRingCat.ofHom (chartEquiv (BaseRing k) t).toRingHom) ≫
    Proj.awayι (projGrading k t) (MvPolynomial.X 0) (X_zero_mem_gr _ _) one_pos

/-- **The chart of the family.** The open immersion `𝒰 = Spec k[c][h][1/N] ⟶ ℙ^t_B`. -/
def chartJ : pencilAffine k f g t ⟶ Proj (projGrading k t) :=
  Spec.map (CommRingCat.ofHom (algebraMap (FibreRing k t) (AffineRing k f g t))) ≫ chartAffine k t

/-- A compactification of the pencil over `B`: a proper `B`-scheme containing `𝒰` as an open subscheme,
standard: `Xbar ≅ ℙ^t_B` over `B`, and `𝒰` is the locus `x₀ N^h(x) ≠ 0` (`x₀ = 1` is the affine chart,
`N^h` the homogenized norm form). This is the compactification `ℙ^t × B` of the paper; the boundary is
`H_∞ ∪ ⋃_α H_α`. -/
structure PencilCompactification where
  /-- the compactified total space -/
  Xbar : Scheme.{u}
  /-- the projection to the base -/
  π : Xbar ⟶ pencilBase k
  /-- the open immersion of the family `𝒰` -/
  j : pencilAffine k f g t ⟶ Xbar
  [isOpenImmersion : IsOpenImmersion j]
  /-- compatibility with the structure maps -/
  comm : j ≫ π = pencilProj k f g t
  /-- `Xbar` is projective space over `B` -/
  e : Xbar ≅ projectiveSpace k t
  /-- the structure map of `Proj` over `B` (the constants `k[c] → (k[c][x])₀`) -/
  e_comm : e.hom ≫ Proj.toSpecZero (projGrading k t) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (projGrading k t 0))) = π
  /-- the open immersion `j` is, via `e`, the standard chart `𝒰 = D₊(x₀ N^h) ⊂ ℙ^t_B` (`chartJ`); this pins
  down the identification of `𝒰` inside `Xbar` (not just its image) -/
  j_chart : j ≫ e.hom = chartJ k f g t
  /-- `𝒰` is the standard affine chart minus the zero locus of the norm form -/
  range_j : (j ≫ e.hom).opensRange =
    Proj.basicOpen (projGrading k t) (MvPolynomial.X 0 * pencilNormHom k f g t)

instance (C : PencilCompactification k f g t) : IsOpenImmersion C.j := C.isOpenImmersion

lemma algebraMap_projGrading_zero_bijective :
    Function.Bijective (algebraMap (BaseRing k) (projGrading k t 0)) := by
  constructor
  · intro a b hab
    have := congrArg Subtype.val hab
    exact MvPolynomial.C_injective _ _ this
  · rintro ⟨x, hx⟩
    by_cases h0 : x = 0
    · exact ⟨0, Subtype.ext (by simp [h0])⟩
    · have hd : x.totalDegree = 0 := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hx |>.totalDegree h0
      have ha := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).1 hd
      exact ⟨x.coeff 0, Subtype.ext (by simpa [MvPolynomial.algebraMap_eq] using ha.symm)⟩

instance (C : PencilCompactification k f g t) : IsProper C.π := by
  rw [← C.e_comm]
  haveI : IsIso (CommRingCat.ofHom (algebraMap (BaseRing k) (projGrading k t 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (algebraMap_projGrading_zero_bijective k t)
  haveI : IsScalarTower (BaseRing k) (projGrading k t 0) (MvPolynomial (Fin (t + 1)) (BaseRing k)) :=
    ⟨fun b x a => by
      rw [Algebra.smul_def b x, Algebra.smul_def b (x • a), mul_smul]
      rw [Algebra.smul_def]
      rfl⟩
  haveI : Algebra.FiniteType (projGrading k t 0) (MvPolynomial (Fin (t + 1)) (BaseRing k)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType (BaseRing k) _ _
  have h0 : IsProper (Proj.toSpecZero (projGrading k t)) := inferInstance
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (projGrading k t 0)))) :=
    inferInstance
  have h1 : IsProper C.e.hom := inferInstance
  have h2 : IsProper (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing k) (projGrading k t 0)))) :=
    inferInstance
  exact MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.comp_mem _ _ _ h0 h2)

end Scheme

end ChowlaDraft.Pencil
