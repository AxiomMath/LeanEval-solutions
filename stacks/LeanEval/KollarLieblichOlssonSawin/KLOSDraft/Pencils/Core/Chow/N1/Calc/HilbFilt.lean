module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbDefs
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.SimpleModule.Basic
public import StacksFrontier.RingTheory.GradedAlgebra.AssociatedPrimesHomogeneous
public import StacksFrontier.RingTheory.HilbertFunction

set_option maxSynthPendingDepth 3

/-!
# Graded prime decomposition

The graded prime filtration part is adapted from `IntersectionTheoryDraft/Ch01/GradedPrimeFiltration.lean`
and `HilbertDegreeAdditive.lean` (the IntersectionTheory project of
AxiomMath, Apache-2.0, the IntersectionTheory project authors).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter Polynomial

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {m : ℕ}

section GPF
namespace HF
open SetLike GradedRing

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- One step of a graded prime filtration of `A ⧸ I`: `J'` is obtained from `J` by adjoining a
homogeneous element `x` of some degree `d` whose colon ideal `(J : x)` is a homogeneous prime
`p`, so that `J' / J ≅ (A ⧸ p)(-d)` as graded `A`-modules. -/
def IsHomogeneousPrimeStep (J J' : Ideal A) : Prop :=
  ∃ (x : A) (d : ℕ) (p : Ideal A), x ∈ 𝒜 d ∧ p.IsPrime ∧ p.IsHomogeneous 𝒜 ∧
    J' = J ⊔ Ideal.span {x} ∧ ∀ r, r ∈ p ↔ r * x ∈ J

variable {𝒜}

/-- The colon ideal `(J : x)` of a homogeneous ideal by a homogeneous element is homogeneous. -/
theorem isHomogeneous_colon_of_mem {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) {x : A} {d : ℕ}
    (hx : x ∈ 𝒜 d) : (J.colon {x}).IsHomogeneous 𝒜 := by
  intro i r hr
  simp only [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
  rw [mul_comm] at hr ⊢
  rw [← GradedRing.proj_apply]
  exact (Stacks.GradedRing.mul_mem_isHomogeneous_iff_forall_proj 𝒜 hJ hx r).mp hr i

/-- **A homogeneous prime is the colon ideal of a homogeneous element.** If `A` is Noetherian and
`J ≠ A` is homogeneous, there is a homogeneous `x ∉ J` whose colon ideal `(J : x)` is a
homogeneous prime. -/
theorem exists_homogeneous_isPrime_colon [IsNoetherianRing A] {J : Ideal A}
    (hJ : J.IsHomogeneous 𝒜) (hJt : J ≠ ⊤) :
    ∃ (x : A) (d : ℕ), x ∈ 𝒜 d ∧ x ∉ J ∧ (J.colon {x}).IsPrime := by
  set C : Set (Ideal A) := {q | ∃ (x : A) (d : ℕ), x ∈ 𝒜 d ∧ x ∉ J ∧ q = J.colon {x}}
  have hC : C.Nonempty := ⟨_, 1, 0, SetLike.GradedOne.one_mem,
    fun h ↦ hJt ((Ideal.eq_top_iff_one J).2 h), rfl⟩
  obtain ⟨q, ⟨x, d, hx, hxJ, rfl⟩, hmax⟩ := (wellFounded_gt (α := Ideal A)).has_min C hC
  refine ⟨x, d, hx, hxJ, ?_⟩
  refine (isHomogeneous_colon_of_mem hJ hx).isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro h
    apply hxJ
    have h1 : (1 : A) ∈ J.colon {x} := h ▸ Submodule.mem_top
    simpa [Submodule.mem_colon_singleton] using h1
  · rintro a b - ⟨e, hb⟩ hab
    by_contra hcon
    obtain ⟨ha, hb'⟩ := not_or.mp hcon
    have hbx : b * x ∉ J := by
      simpa [Submodule.mem_colon_singleton, smul_eq_mul] using hb'
    have hle : J.colon {x} ≤ J.colon {b * x} := by
      intro r hr
      simp only [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
      rw [← mul_assoc, mul_comm r b, mul_assoc]
      exact J.mul_mem_left b hr
    have hmem : J.colon {b * x} ∈ C := ⟨b * x, e + d, SetLike.GradedMul.mul_mem hb hx, hbx, rfl⟩
    have heq : J.colon {b * x} = J.colon {x} := by
      by_contra hne
      exact hmax _ hmem (lt_of_le_of_ne hle (Ne.symm hne))
    apply ha
    rw [← heq]
    simp only [Submodule.mem_colon_singleton, smul_eq_mul] at hab ⊢
    rw [← mul_assoc]
    exact hab

variable (𝒜) in
/-- **Graded prime filtration** (Fulton, §1.6; the graded form of Bourbaki's filtration with
prime quotients). If `A` is a Noetherian graded ring and `I` a homogeneous ideal, there is a chain
of homogeneous ideals `I = J₀ ⊆ J₁ ⊆ ⋯ ⊆ J_r = A` in which each step adjoins one homogeneous
element whose colon ideal is a homogeneous prime. Equivalently, the graded `A`-module `A ⧸ I` has
a filtration by graded submodules `Jᵢ / I` whose successive quotients are shifts of `A ⧸ pᵢ`
with `pᵢ` homogeneous primes. -/
theorem exists_relSeries_isHomogeneousPrimeStep [IsNoetherianRing A] (I : Ideal A)
    (hI : I.IsHomogeneous 𝒜) :
    ∃ s : RelSeries {(J, J') : Ideal A × Ideal A | IsHomogeneousPrimeStep 𝒜 J J'},
      s.head = I ∧ s.last = ⊤ := by
  suffices h : (⊤ : Ideal A).IsHomogeneous 𝒜 ∧
      ∃ s : RelSeries {(J, J') : Ideal A × Ideal A | IsHomogeneousPrimeStep 𝒜 J J'},
        s.head = I ∧ s.last = ⊤ from h.2
  refine WellFoundedGT.induction_top ⟨I, hI, .singleton _ I, rfl, rfl⟩ ?_
  rintro N hN ⟨hNh, s, hs₁, hs₂⟩
  subst hs₂
  obtain ⟨x, d, hx, hxN, hp⟩ := exists_homogeneous_isPrime_colon hNh hN
  have hstep : IsHomogeneousPrimeStep 𝒜 s.last (s.last ⊔ Ideal.span {x}) :=
    ⟨x, d, s.last.colon {x}, hx, hp, isHomogeneous_colon_of_mem hNh hx, rfl, fun r ↦ by
      simp [Submodule.mem_colon_singleton, smul_eq_mul]⟩
  refine ⟨s.last ⊔ Ideal.span {x}, lt_of_le_of_ne le_sup_left fun h ↦ hxN ?_,
    hNh.sup (Ideal.homogeneous_span _ _ ?_), s.snoc _ hstep, by simpa using hs₁, by simp⟩
  · rw [h]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  · rintro _ rfl
    exact ⟨d, hx⟩

/-! ### Localizing a prime filtration at a prime -/

section Localization

variable {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]

/-- The length of `(R ⧸ J)_P` over `R_P`. -/
abbrev localizedQuotientLength (J : Ideal R) : ℕ∞ :=
  Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ J))

/-- **One step of a prime filtration, localized.** If `J' = J + (x)` and `(J : x) = p`, then
`0 → R ⧸ p → R ⧸ J → R ⧸ J' → 0` is exact (the first map is multiplication by `x`), and so is its
localization at `P`; hence `ℓ((R ⧸ J)_P) = ℓ((R ⧸ p)_P) + ℓ((R ⧸ J')_P)`. -/
theorem localizedQuotientLength_eq_add {J J' p : Ideal R} {x : R}
    (hJ' : J' = J ⊔ Ideal.span {x}) (hp : ∀ r, r ∈ p ↔ r * x ∈ J) :
    localizedQuotientLength P J = localizedQuotientLength P p + localizedQuotientLength P J' := by
  have hle : J ≤ J' := hJ' ▸ le_sup_left
  let f : R ⧸ p →ₗ[R] R ⧸ J := Submodule.liftQ p (Submodule.mkQ J ∘ₗ LinearMap.mulRight R x)
    fun r hr ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (hp r).1 hr
  let g : R ⧸ J →ₗ[R] R ⧸ J' := Submodule.mapQ J J' LinearMap.id hle
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective p y
    simp only [LinearMap.mem_ker, f, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hp r).2 hy
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective J' y
    exact ⟨Submodule.mkQ J a, rfl⟩
  have hex : Function.Exact f g := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective J y
    simp only [g, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply,
      Submodule.Quotient.mk_eq_zero, Set.mem_range]
    constructor
    · intro ha
      rw [hJ', Submodule.mem_sup] at ha
      obtain ⟨j, hj, y, hy, rfl⟩ := ha
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨Submodule.mkQ p r, ?_⟩
      simp only [f, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.mulRight_apply]
      rw [Submodule.Quotient.eq]
      simpa using J.neg_mem hj
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective p y
      simp only [f, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.mulRight_apply] at hy
      rw [Submodule.Quotient.eq] at hy
      have h1 : r * x - a ∈ J' := hle hy
      have h2 : r * x ∈ J' := hJ' ▸ Ideal.mem_sup_right (Ideal.mul_mem_left _ r
        (Ideal.mem_span_singleton_self x))
      simpa using J'.sub_mem h2 h1
  exact Module.length_eq_add_of_exact (LocalizedModule.map P.primeCompl f)
    (LocalizedModule.map P.primeCompl g) (LocalizedModule.map_injective _ f hf)
    (LocalizedModule.map_surjective _ g hg) (LocalizedModule.map_exact _ f g hex)

/-- In `R ⧸ J`, the scalar action of `r` on the class of `a` is the class of `r * a`. -/
private theorem smul_quotient_mk_eq (J : Ideal R) (r a : R) :
    r • (Submodule.Quotient.mk a : R ⧸ J) = Submodule.Quotient.mk (r * a) := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul]

/-- `(R ⧸ p)_P = 0` when `p ⊄ P`. -/
theorem localizedQuotientLength_eq_zero_of_not_le {p : Ideal R} (hp : ¬ p ≤ P) :
    localizedQuotientLength P p = 0 := by
  obtain ⟨s, hsp, hsP⟩ := Set.not_subset.mp hp
  rw [localizedQuotientLength, Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro m
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p m
  refine ⟨s, hsP, ?_⟩
  rw [smul_quotient_mk_eq, Submodule.Quotient.mk_eq_zero]
  exact p.mul_mem_right a hsp

/-- `(R ⧸ R)_P = 0`. -/
theorem localizedQuotientLength_top : localizedQuotientLength P ⊤ = 0 := by
  rw [localizedQuotientLength, Module.length_eq_zero_iff]
  infer_instance

/-- `(R ⧸ P)_P` is the residue field of `R_P`, a simple `R_P`-module. -/
theorem localizedQuotientLength_self : localizedQuotientLength P P = 1 := by
  rw [localizedQuotientLength, Module.length_eq_one_iff,
    isSimpleModule_iff_toSpanSingleton_surjective]
  have hzero : ∀ (a : R) (t : P.primeCompl),
      LocalizedModule.mk (Submodule.Quotient.mk a : R ⧸ P) t = 0 ↔ a ∈ P := by
    intro a t
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    simp only [smul_zero, one_smul, Submonoid.smul_def, smul_quotient_mk_eq,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨u, h⟩
      exact (Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left u.2
    · intro ha
      exact ⟨1, P.mul_mem_left _ ha⟩
  refine ⟨⟨LocalizedModule.mk (Submodule.Quotient.mk 1) 1, 0, fun h ↦ ?_⟩, fun x hx y ↦ ?_⟩
  · exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one P).2 ((hzero 1 1).1 h))
  induction x using LocalizedModule.induction_on with
  | h m t =>
  induction y using LocalizedModule.induction_on with
  | h m' t' =>
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective P m
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective P m'
  have ha : a ∈ P.primeCompl := fun h ↦ hx ((hzero a t).2 h)
  refine ⟨Localization.mk (b * t) (t' * ⟨a, ha⟩), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, smul_quotient_mk_eq, Submonoid.coe_mul]
  congr 1
  ring

end Localization

/-! ### Graded prime filtrations as explicit data -/

variable (𝒜) in
/-- A **graded prime filtration** of `A ⧸ I`: homogeneous ideals
`I = J₀ ⊆ J₁ ⊆ ⋯ ⊆ J_r = A` with `J_{i+1} = J_i + (xᵢ)` for a homogeneous `xᵢ` of degree `dᵢ`
and `(J_i : xᵢ) = pᵢ` a homogeneous prime. The graded submodules `Mᵢ = Jᵢ / I` of `A ⧸ I` then
satisfy `Mᵢ₊₁ / Mᵢ ≅ (A ⧸ pᵢ)(-dᵢ)`, the isomorphism sending the class of `a` to that of `a xᵢ`. -/
structure HomogeneousPrimeFiltration (I : Ideal A) where
  /-- The number `r` of steps. -/
  length : ℕ
  /-- The ideals `J₀ ⊆ ⋯ ⊆ J_r`. -/
  ideal : Fin (length + 1) → Ideal A
  /-- The homogeneous generator `xᵢ` adjoined at step `i`. -/
  gen : Fin length → A
  /-- The degree `dᵢ` of `xᵢ`. -/
  deg : Fin length → ℕ
  /-- The homogeneous prime `pᵢ = (Jᵢ : xᵢ)`. -/
  prime : Fin length → Ideal A
  ideal_zero : ideal 0 = I
  ideal_last : ideal (Fin.last length) = ⊤
  gen_mem : ∀ i, gen i ∈ 𝒜 (deg i)
  isPrime : ∀ i, (prime i).IsPrime
  isHomogeneous : ∀ i, (prime i).IsHomogeneous 𝒜
  ideal_succ : ∀ i, ideal i.succ = ideal i.castSucc ⊔ Ideal.span {gen i}
  mem_prime_iff : ∀ i r, r ∈ prime i ↔ r * gen i ∈ ideal i.castSucc

namespace HomogeneousPrimeFiltration

variable {I : Ideal A}

/-- A graded prime filtration of `A ⧸ I` exists when `A` is Noetherian and `I` homogeneous. -/
theorem nonempty [IsNoetherianRing A] (hI : I.IsHomogeneous 𝒜) :
    Nonempty (HomogeneousPrimeFiltration 𝒜 I) := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_relSeries_isHomogeneousPrimeStep 𝒜 I hI
  choose x d p hx hp hph hsucc hmem using
    fun i : Fin s.length ↦ (show IsHomogeneousPrimeStep 𝒜 (s i.castSucc) (s i.succ) by
      have h := s.step i
      simp only [Set.mem_setOf_eq] at h
      exact h)
  exact ⟨⟨s.length, s, x, d, p, hs₁, hs₂, hx, hp, hph, hsucc, hmem⟩⟩

variable (F : HomogeneousPrimeFiltration 𝒜 I)

/-- Every ideal of the filtration contains `I`. -/
theorem le_ideal (i : Fin (F.length + 1)) : I ≤ F.ideal i := by
  induction i using Fin.induction with
  | zero => exact F.ideal_zero.ge
  | succ i ih => exact ih.trans (F.ideal_succ i ▸ le_sup_left)

/-- Every prime of the filtration contains `I`. -/
theorem le_prime (i : Fin F.length) : I ≤ F.prime i := fun r hr ↦
  (F.mem_prime_iff i r).2 ((F.ideal i.castSucc).mul_mem_right _ (F.le_ideal i.castSucc hr))

/-- Telescoping a sum along `Fin`. -/
private theorem telescope_fin {r : ℕ} (f : Fin (r + 1) → ℕ∞) (g : Fin r → ℕ∞)
    (h : ∀ i, f i.castSucc = g i + f i.succ) (hlast : f (Fin.last r) = 0) :
    f 0 = ∑ i, g i := by
  induction r with
  | zero => simpa using hlast
  | succ r ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h i.succ) hlast]
    exact h 0

/-- **The multiplicity of a minimal prime in a prime filtration.** If `P` is a minimal prime of
`I`, the number of steps `i` with `pᵢ = P` is the length of `(A ⧸ I)_P` over `A_P`: localizing
the filtration at `P` kills every quotient `A ⧸ pᵢ` with `pᵢ ≠ P`, and leaves the residue field of
`A_P` for each `pᵢ = P`. -/
theorem localizedQuotientLength_eq_card (P : Ideal A) [P.IsPrime] (hP : P ∈ I.minimalPrimes) :
    localizedQuotientLength P I = ((Finset.univ.filter fun i ↦ F.prime i = P).card : ℕ∞) := by
  have hval : ∀ i, localizedQuotientLength P (F.prime i) = if F.prime i = P then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [h, localizedQuotientLength_self]
    · refine localizedQuotientLength_eq_zero_of_not_le P fun hle ↦ h ?_
      exact le_antisymm hle (hP.2 ⟨F.isPrime i, F.le_prime i⟩ hle)
  have h0 := telescope_fin (fun i ↦ localizedQuotientLength P (F.ideal i))
    (fun i ↦ localizedQuotientLength P (F.prime i))
    (fun i ↦ localizedQuotientLength_eq_add P (F.ideal_succ i) (F.mem_prime_iff i))
    (by simp only [F.ideal_last]; exact localizedQuotientLength_top P)
  simp only [F.ideal_zero] at h0
  rw [h0]
  simp_rw [hval]
  rw [Finset.sum_boole]

end HomogeneousPrimeFiltration

/-! ### Hilbert function along a graded prime filtration -/

section HilbertFunction
open Stacks.HilbertFunction.PolynomialQuotient

variable {k : Type*} [Field k] {d : ℕ}

/-- For a homogeneous ideal `J` and a form `x` of degree `e ≤ t`,
`(J + (x))_t = J_t + x · S_{t - e}`. -/
theorem gradedPieceI_sup_span_singleton {J : Ideal (MvPolynomial (Fin d) k)}
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k))
    {x : MvPolynomial (Fin d) k} {e t : ℕ}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin d) k e) (het : e ≤ t) :
    gradedPieceI (J ⊔ Ideal.span {x}) t =
      gradedPieceI J t ⊔ (gradedPieceS k d (t - e)).map (LinearMap.mulLeft k x) := by
  apply le_antisymm
  · rintro y ⟨hy, hyt⟩
    obtain ⟨j, hj, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hdec : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k)
        (j + c * x) t : MvPolynomial (Fin d) k) = j + c * x :=
      DirectSum.decompose_of_mem_same _ hyt
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.coe_decompose_mul_of_right_mem_of_le _ hx het] at hdec
    rw [← hdec]
    refine Submodule.add_mem_sup ⟨hJ t hj, Submodule.coe_mem _⟩
      ⟨_, Submodule.coe_mem (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin d) k) c (t - e)), ?_⟩
    simp [mul_comm]
  · refine sup_le (inf_le_inf_right _ fun y hy ↦ Ideal.mem_sup_left hy) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨Ideal.mem_sup_right (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self x)), ?_⟩
    have := SetLike.mul_mem_graded hx ha
    rwa [Nat.add_sub_cancel' het] at this

/-- If `P = (J : x)` for a form `x` of degree `e ≤ t`, then `J_t ∩ x · S_{t - e} = x · P_{t - e}`. -/
theorem gradedPieceI_inf_map_mulLeft {J P : Ideal (MvPolynomial (Fin d) k)}
    {x : MvPolynomial (Fin d) k} {e t : ℕ}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin d) k e) (het : e ≤ t)
    (hP : ∀ r, r ∈ P ↔ r * x ∈ J) :
    gradedPieceI J t ⊓ (gradedPieceS k d (t - e)).map (LinearMap.mulLeft k x) =
      (gradedPieceI P (t - e)).map (LinearMap.mulLeft k x) := by
  apply le_antisymm
  · rintro _ ⟨⟨hyJ, -⟩, ⟨a, ha, rfl⟩⟩
    refine ⟨a, ⟨(hP a).2 ?_, ha⟩, rfl⟩
    simpa [mul_comm] using hyJ
  · rintro _ ⟨a, ⟨haP, ha⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨a, ha, rfl⟩⟩
    · simpa [mul_comm] using (hP a).1 haP
    · have := SetLike.mul_mem_graded hx ha
      rwa [Nat.add_sub_cancel' het] at this

/-- Multiplication by a nonzero polynomial preserves the dimension of a subspace. -/
theorem finrank_map_mulLeft {x : MvPolynomial (Fin d) k} (hx : x ≠ 0)
    (N : Submodule k (MvPolynomial (Fin d) k)) :
    Module.finrank k (N.map (LinearMap.mulLeft k x)) = Module.finrank k N :=
  (Submodule.equivMapOfInjective _ (fun a b h ↦ mul_left_cancel₀ hx h) N).finrank_eq.symm

/-- **The Hilbert function along one step of a prime filtration.** For a homogeneous ideal `J`, a
nonzero form `x` of degree `e` and `P = (J : x)`, the sequence
`0 → (S / P)_{t - e} → (S / J)_t → (S / (J + (x)))_t → 0` (multiplication by `x`) is exact for
`t ≥ e`, so the Hilbert functions add up. -/
theorem hilbertFunction_eq_add_hilbertFunction_colon {J P : Ideal (MvPolynomial (Fin d) k)}
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k))
    {x : MvPolynomial (Fin d) k} {e t : ℕ}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin d) k e) (hx0 : x ≠ 0) (het : e ≤ t)
    (hP : ∀ r, r ∈ P ↔ r * x ∈ J) :
    hilbertFunction J t = hilbertFunction (J ⊔ Ideal.span {x}) t + hilbertFunction P (t - e) := by
  have hS : ∀ s, FiniteDimensional k (gradedPieceS k d s) := fun s ↦ by
    unfold gradedPieceS; infer_instance
  have hI : ∀ (Q : Ideal (MvPolynomial (Fin d) k)) s, FiniteDimensional k (gradedPieceI Q s) :=
    fun Q s ↦ Submodule.finiteDimensional_of_le (inf_le_right : gradedPieceI Q s ≤ _)
  set M := (gradedPieceS k d (t - e)).map (LinearMap.mulLeft k x)
  have hM : FiniteDimensional k M := Module.Finite.map _ _
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (gradedPieceI J t) M
  rw [← gradedPieceI_sup_span_singleton hJ hx het, gradedPieceI_inf_map_mulLeft hx het hP,
    finrank_map_mulLeft hx0, finrank_map_mulLeft hx0] at h1
  have h2 : Module.finrank k (gradedPieceI (J ⊔ Ideal.span {x}) t) ≤
      Module.finrank k (gradedPieceS k d t) := Submodule.finrank_mono inf_le_right
  have h3 : Module.finrank k (gradedPieceI P (t - e)) ≤
      Module.finrank k (gradedPieceS k d (t - e)) := Submodule.finrank_mono inf_le_right
  unfold hilbertFunction
  omega

/-- The Hilbert function of the unit ideal vanishes. -/
theorem hilbertFunction_top (t : ℕ) :
    hilbertFunction (⊤ : Ideal (MvPolynomial (Fin d) k)) t = 0 := by
  have : gradedPieceI (⊤ : Ideal (MvPolynomial (Fin d) k)) t = gradedPieceS k d t :=
    inf_eq_right.2 fun _ _ ↦ trivial
  rw [hilbertFunction, this, Nat.sub_self]

/-- Telescoping a sum along `Fin`, in `ℕ`. -/
private theorem telescope_nat {r : ℕ} (f : Fin (r + 1) → ℕ) (g : Fin r → ℕ)
    (h : ∀ i, f i.castSucc = g i + f i.succ) (hlast : f (Fin.last r) = 0) :
    f 0 = ∑ i, g i := by
  induction r with
  | zero => simpa using hlast
  | succ r ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h i.succ) hlast]
    exact h 0

/-- **The Hilbert function along a graded prime filtration.** If `I = J₀ ⊆ ⋯ ⊆ J_r = S` is a
graded prime filtration of `S / I` with steps `(S / 𝔭ᵢ)(-dᵢ)`, then
`dim (S / I)_t = Σᵢ dim (S / 𝔭ᵢ)_{t - dᵢ}` for every `t ≥ max dᵢ`. -/
theorem hilbertFunction_eq_sum {I : Ideal (MvPolynomial (Fin d) k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k))
    (F : HomogeneousPrimeFiltration (MvPolynomial.homogeneousSubmodule (Fin d) k) I) {t : ℕ}
    (ht : ∀ i, F.deg i ≤ t) :
    hilbertFunction I t = ∑ i, hilbertFunction (F.prime i) (t - F.deg i) := by
  have hhom : ∀ i, (F.ideal i).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [F.ideal_zero]; exact hI
    | succ i ih =>
      rw [F.ideal_succ]
      refine ih.sup (Ideal.homogeneous_span _ _ ?_)
      rintro _ rfl
      exact ⟨_, F.gen_mem i⟩
  have hgen : ∀ i, F.gen i ≠ 0 := by
    intro i h0
    refine (F.isPrime i).ne_top (eq_top_iff.2 fun r _ ↦ (F.mem_prime_iff i r).2 ?_)
    rw [h0, mul_zero]
    exact zero_mem _
  have h := telescope_nat (fun i ↦ hilbertFunction (F.ideal i) t)
    (fun i ↦ hilbertFunction (F.prime i) (t - F.deg i))
    (fun i ↦ by
      rw [hilbertFunction_eq_add_hilbertFunction_colon (hhom i.castSucc) (F.gen_mem i) (hgen i)
        (ht i) (F.mem_prime_iff i), ← F.ideal_succ, add_comm])
    (by simp only [F.ideal_last]; exact hilbertFunction_top t)
  simpa only [F.ideal_zero] using h

end HilbertFunction

end HF
end GPF

/-- **Graded prime filtration** (Fulton §1.6; Stacks 00L0 graded version): for a homogeneous
ideal `I` of `Ω[x]` there are homogeneous primes `P_i ⊇ I` and shifts `a_i` with
`h_I(n) = Σ h_{P_i}(n - a_i)` for `n ≫ 0`, and every minimal prime of `I` is one of the `P_i`
(the multiplicity of `P` is `length_{S_P}(S/I)_P ≥ 1`).
Source: `IntersectionTheoryDraft/Ch01/HilbertDegreeAdditive.lean`
(`hilbertFunction_eq_sum_of_homogeneousPrimeFiltration`) and `GradedPrimeFiltrationProjective.lean`. -/
theorem exists_shifted_prime_decomp {Ω : Type u} [Field Ω] (I : Ideal (Poly m Ω)) (hI : IsHom I) :
    ∃ (r : ℕ) (Q : Fin r → Ideal (Poly m Ω)) (a : Fin r → ℕ),
      (∀ i, (Q i).IsPrime ∧ IsHom (Q i) ∧ I ≤ Q i) ∧
      (∀ᶠ n : ℕ in atTop, hilbFn I n = ∑ i, hilbFn (Q i) (n - a i)) ∧
      ∀ P ∈ I.minimalPrimes, ∃ i, Q i = P := by
  obtain ⟨F⟩ := HF.HomogeneousPrimeFiltration.nonempty
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Ω) hI
  refine ⟨F.length, F.prime, F.deg, fun i ↦ ⟨F.isPrime i, F.isHomogeneous i, F.le_prime i⟩, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (∑ i, F.deg i)] with n hn
    rw [hilbFn_eq_hilbertFunction, HF.hilbertFunction_eq_sum hI F
      (fun i ↦ (Finset.single_le_sum (f := F.deg) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hn)]
    exact Finset.sum_congr rfl fun i _ ↦ (hilbFn_eq_hilbertFunction _ _).symm
  · intro P hP
    haveI : P.IsPrime := hP.1.1
    have h := F.localizedQuotientLength_eq_card P hP
    have h0 : HF.localizedQuotientLength P I ≠ 0 := by
      rw [HF.localizedQuotientLength, Ne, Module.length_eq_zero_iff,
        LocalizedModule.subsingleton_iff]
      intro hs
      obtain ⟨s, hsP, hs0⟩ := hs 1
      have h1 : Ideal.Quotient.mk I s = 0 := by
        simpa [Algebra.smul_def] using hs0
      exact hsP (hP.1.2 (Ideal.Quotient.eq_zero_iff_mem.1 h1))
    rw [h] at h0
    have : (Finset.univ.filter fun i ↦ F.prime i = P).Nonempty := by
      rw [← Finset.card_pos]
      exact Nat.pos_of_ne_zero fun h' ↦ h0 (by simp [h'])
    obtain ⟨i, hi⟩ := this
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩


end KLOS.Chow.N1.Calc.Emb

end
