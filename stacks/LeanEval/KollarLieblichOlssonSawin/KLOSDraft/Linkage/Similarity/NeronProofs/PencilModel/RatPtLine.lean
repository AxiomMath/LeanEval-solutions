module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

set_option maxSynthPendingDepth 3

/-!
# `k`-rational points of the projective line meet every nonempty open

For an infinite field `k`, every nonempty open subscheme of `ℙ¹_k` has a `k`-rational point.
The rational points `a ∈ k` of the chart `D₊(X₁) = Spec A`, `A = k[X₀,X₁]_{(X₁)}`, are the
evaluations `ψ_a : A → k` at `(a, 1)`; a nonzero element of `A` does not vanish at all of them.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial KLOS.Neron

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace KLOS.Neron.Line

variable (k : Type u) [Field k]

/-- The standard grading of `k[x₀, x₁]` by homogeneous submodules. -/
abbrev 𝒜 : ℕ → Submodule k (MvPolynomial (Fin 2) k) := MvPolynomial.homogeneousSubmodule (Fin 2) k

/-- The coordinate `x₁ ∈ k[x₀, x₁]`, a homogeneous element of degree one. -/
abbrev f1 : MvPolynomial (Fin 2) k := X 1

theorem f1_mem : f1 k ∈ 𝒜 k 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (isHomogeneous_X k 1)

/-- The ring of degree-zero fractions `HomogeneousLocalization.Away 𝒜 x₁`, the coordinate ring of the affine chart `x₁ ≠ 0` of `ℙ¹`. -/
abbrev AA := HomogeneousLocalization.Away (𝒜 k) (f1 k)

/-- Evaluation at `(a, 1)`. -/
def ev (a : k) : MvPolynomial (Fin 2) k →+* k := eval₂Hom (RingHom.id k) ![a, 1]

theorem ev_f1 (a : k) : ev k a (f1 k) = 1 := by simp [ev, f1]

/-- The inclusion of the homogeneous localization `AA` into the localization `k[x₀,x₁][1/x₁]`, as a ring homomorphism. -/
def valHom : AA k →+* Localization.Away (f1 k) where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

/-- Evaluation at `(a, 1)` on the chart ring. -/
def psi (a : k) : AA k →+* k :=
  (IsLocalization.Away.lift (f1 k) (g := ev k a) (by rw [ev_f1]; exact isUnit_one)).comp
    (valHom k)

theorem psi_algebraMap (a : k) (P : MvPolynomial (Fin 2) k) :
    IsLocalization.Away.lift (f1 k) (g := ev k a) (by rw [ev_f1]; exact isUnit_one)
      (algebraMap _ (Localization.Away (f1 k)) P) = ev k a P :=
  IsLocalization.lift_eq _ _

theorem eval₂_smul_of_isHomogeneous' {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : MvPolynomial (Fin 2) R) (d : ℕ) (hg : g.IsHomogeneous d) (u : A) (v : Fin 2 → A) :
    MvPolynomial.eval₂ φ (fun i => u * v i) g = u ^ d * MvPolynomial.eval₂ φ v g := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    have := hg (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem psi_ne [Infinite k] (z : AA k) (hz : z ≠ 0) : ∃ a, psi k a z ≠ 0 := by
  by_contra! h
  obtain ⟨n, hn⟩ := (HomogeneousLocalization.Away.eventually_smul_mem (f1_mem k) z).exists
  obtain ⟨P, hP, hPe⟩ := hn
  have hPh : P.IsHomogeneous n := by
    simpa [MvPolynomial.mem_homogeneousSubmodule] using hP
  have hev : ∀ a, ev k a P = 0 := by
    intro a
    have := congrArg
      (IsLocalization.Away.lift (f1 k) (g := ev k a) (by rw [ev_f1]; exact isUnit_one)) hPe
    rw [psi_algebraMap, Algebra.smul_def, map_mul, psi_algebraMap, map_pow] at this
    simp only [ev_f1, one_pow, one_mul] at this
    rw [this]
    exact h a
  have hP0 : P = 0 := by
    have : P * f1 k = 0 := by
      refine MvPolynomial.funext fun x => ?_
      simp only [map_mul, map_zero, f1, eval_X]
      by_cases h1 : x 1 = 0
      · simp [h1]
      · have hx : x = fun i => x 1 * ![x 0 / x 1, 1] i := by
          funext i; fin_cases i <;> simp [h1]
          field_simp
        have h2 : MvPolynomial.eval x P = x 1 ^ n * ev k (x 0 / x 1) P := by
          have := eval₂_smul_of_isHomogeneous' (RingHom.id k) P n hPh (x 1) ![x 0 / x 1, 1]
          change MvPolynomial.eval₂ (RingHom.id k) x P = _
          conv_lhs => rw [hx]
          exact this
        rw [h2, hev]; simp
    exact (mul_eq_zero.1 this).resolve_right (MvPolynomial.X_ne_zero 1)
  apply hz
  subst hP0
  rw [map_zero, Algebra.smul_def, map_pow] at hPe
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (f1 k)) (f1 k)) :=
    IsLocalization.Away.algebraMap_isUnit (f1 k)
  have h0 : HomogeneousLocalization.val z = 0 := (hu.pow n).mul_right_eq_zero.1 hPe.symm
  exact HomogeneousLocalization.val_injective _ (h0.trans HomogeneousLocalization.val_zero.symm)

/-- The rational point `(a : 1)` of `ℙ¹_k`. -/
def sec (a : k) : Spec (.of k) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (psi k a)) ≫ Proj.awayι (𝒜 k) (f1 k) (f1_mem k) one_pos

theorem sec_comp (a : k) : sec k a ≫ P1.toSpec k = 𝟙 _ := by
  unfold sec P1.toSpec KLOS.LeanEvalDefs.projToSpec
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_id]
  congr 1
  ext c
  change psi k a (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (f1 k))
    (algebraMap k (homogeneousSubmodule (Fin 2) k 0) c)) = c
  have h1 : valHom k (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (f1 k))
      (algebraMap k (homogeneousSubmodule (Fin 2) k 0) c)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (f1 k)) (MvPolynomial.C c) := by
    show (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (f1 k))
      (algebraMap k (homogeneousSubmodule (Fin 2) k 0) c)).val = _
    simp only [HomogeneousLocalization.fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, HomogeneousLocalization.val_mk]
    exact (Localization.mk_one_eq_algebraMap _)
  show IsLocalization.Away.lift (f1 k) (g := ev k a) (by rw [ev_f1]; exact isUnit_one)
    (valHom k _) = c
  rw [h1, psi_algebraMap]
  simp [ev]

theorem exists_sec_range_subset [Infinite k] (W : (P1 k).Opens) (hW : Nonempty W) :
    ∃ a : k, Set.range (sec k a) ⊆ (W : Set (P1 k)) := by
  haveI : IsIntegral (P1 k) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  set ι := Proj.awayι (𝒜 k) (f1 k) (f1_mem k) one_pos with hι
  obtain ⟨w⟩ := hW
  have hD : (Proj.basicOpen (𝒜 k) (f1 k) : Set (P1 k)) = Set.range ι := by
    have := Proj.opensRange_awayι (𝒜 k) (f1 k) (f1_mem k) one_pos
    rw [← this]; rfl
  haveI : Nonempty (AA k) := ⟨0⟩
  haveI : Nontrivial (AA k) := (psi k 0).domain_nontrivial
  obtain ⟨x0⟩ : Nonempty (PrimeSpectrum (AA k)) := inferInstance
  obtain ⟨y, hyW, hyD⟩ := nonempty_preirreducible_inter W.isOpen
    (Proj.basicOpen (𝒜 k) (f1 k)).isOpen ⟨w.1, w.2⟩ ⟨ι x0, by
      rw [hD]; exact ⟨x0, rfl⟩⟩
  rw [hD] at hyD
  obtain ⟨x, rfl⟩ := hyD
  have hopen : IsOpen (ι ⁻¹' (W : Set (P1 k))) := W.isOpen.preimage ι.continuous
  obtain ⟨_, ⟨g, rfl⟩, hxg, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show x ∈ ι ⁻¹' (W : Set (P1 k)) from hyW) hopen
  have hg : g ≠ 0 := by
    rintro rfl
    exact hxg (by simpa using x.asIdeal.zero_mem)
  obtain ⟨a, ha⟩ := psi_ne k g hg
  refine ⟨a, ?_⟩
  rintro _ ⟨pt, rfl⟩
  refine hsub ?_
  haveI := pt.isPrime
  have hpt : pt.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  change g ∉ Ideal.comap (psi k a) pt.asIdeal
  rw [hpt, Ideal.mem_comap, Ideal.mem_bot]
  exact ha

end KLOS.Neron.Line

end
