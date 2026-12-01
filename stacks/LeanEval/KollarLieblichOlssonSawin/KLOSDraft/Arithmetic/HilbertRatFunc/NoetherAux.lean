module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for Bertini–Noether (`Noether.lean`)

Generic monic polynomials in `A[t][X]` with bounded `t`-degrees, the ideal of factorizations of
a monic `g ∈ R[t][X]`, and a degree bound for monic factors via `Polynomial.Bivariate.swap`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc.NoetherAux

section Generic

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The monic polynomial `X^e + ∑_{i<e} (∑_{j≤D} a i j t^j) X^i ∈ A[t][X]`. -/
def gp (e D : ℕ) (a : ℕ → ℕ → A) : A[X][X] :=
  X ^ e + ∑ i : Fin e, C (∑ j ∈ Finset.range (D + 1), C (a i j) * X ^ j) * X ^ (i : ℕ)

lemma gp_degree_lt (e D : ℕ) (a : ℕ → ℕ → A) :
    (∑ i : Fin e, C (∑ j ∈ Finset.range (D + 1), C (a i j) * X ^ j) * X ^ (i : ℕ)).degree <
      (e : WithBot ℕ) :=
  degree_sum_fin_lt (fun i : Fin e => ∑ j ∈ Finset.range (D + 1), C (a i j) * X ^ j)

lemma gp_monic [Nontrivial A] (e D : ℕ) (a : ℕ → ℕ → A) : (gp e D a).Monic :=
  monic_X_pow_add (gp_degree_lt e D a)

lemma gp_natDegree [Nontrivial A] (e D : ℕ) (a : ℕ → ℕ → A) : (gp e D a).natDegree = e := by
  unfold gp
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact gp_degree_lt e D a

lemma map_gp (f : A →+* B) (e D : ℕ) (a : ℕ → ℕ → A) :
    (gp e D a).map (mapRingHom f) = gp e D (fun i j => f (a i j)) := by
  simp [gp, Polynomial.map_sum]

lemma gp_congr {e D : ℕ} {a a' : ℕ → ℕ → A} (h : ∀ i < e, ∀ j < D + 1, a i j = a' i j) :
    gp e D a = gp e D a' := by
  unfold gp
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h i i.isLt j (Finset.mem_range.1 hj)]

lemma gp_of {p : A[X][X]} (hp : p.Monic) {e D : ℕ} (he : p.natDegree = e)
    (hD : ∀ i, (p.coeff i).natDegree ≤ D) : gp e D (fun i j => (p.coeff i).coeff j) = p := by
  conv_rhs => rw [hp.as_sum]
  rw [he, gp, ← Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← as_sum_range_C_mul_X_pow' (p.coeff i) (Nat.lt_succ_of_le (hD i))]

end Generic

section Swap

open Polynomial.Bivariate

lemma swap_coeff_coeff {K : Type*} [CommSemiring K] (p : K[X][X]) (i j : ℕ) :
    ((swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : m = j <;> by_cases h2 : n = i <;> simp [h1, h2, coeff_monomial]

/-- Monic factors of `G ∈ K[t][X]` have `t`-degrees bounded by those of `G`. -/
lemma natDegree_coeff_le_of_mul_eq {K : Type*} [CommRing K] [IsDomain K] {f h G : K[X][X]}
    (hf : f.Monic) (hh : h.Monic) (hfh : f * h = G) {D : ℕ}
    (hG : ∀ i, (G.coeff i).natDegree ≤ D) (i : ℕ) : (f.coeff i).natDegree ≤ D := by
  have hsw : ∀ p : K[X][X], ∀ i, (p.coeff i).natDegree ≤ (swap p).natDegree := fun p i =>
    natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
  have hGD : (swap G).natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    ext i
    rw [swap_coeff_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG i) hj)
  have hf0 : swap f ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]; exact hf.ne_zero
  have hh0 : swap h ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]; exact hh.ne_zero
  have := natDegree_mul hf0 hh0
  rw [← map_mul, hfh] at this
  exact (hsw f i).trans (by omega)

end Swap


section Ideal

variable {R B : Type*} [CommRing R] [CommRing B]

/-- Coefficient functions read off a point `x : Bool × Fin n × Fin (D+1) → A`. -/
def ex {A : Type*} [Zero A] {n D : ℕ} (x : Bool × Fin n × Fin (D + 1) → A) (b : Bool) :
    ℕ → ℕ → A :=
  fun i j => if h : i < n ∧ j < D + 1 then x (b, ⟨i, h.1⟩, ⟨j, h.2⟩) else 0

/-- `g - u v` for the generic monic `u, v` of `X`-degrees `e, n - e`. -/
def facPoly (g : R[X][X]) (n e D : ℕ) : (MvPolynomial (Bool × Fin n × Fin (D + 1)) R)[X][X] :=
  g.map (mapRingHom MvPolynomial.C) -
    gp e D (ex MvPolynomial.X false) * gp (n - e) D (ex MvPolynomial.X true)

/-- The ideal of factorizations `g = u v`. -/
def facIdeal (g : R[X][X]) (n e D : ℕ) : Ideal (MvPolynomial (Bool × Fin n × Fin (D + 1)) R) :=
  Ideal.span (Set.range fun ij : ℕ × ℕ => ((facPoly g n e D).coeff ij.1).coeff ij.2)

lemma facIdeal_le_ker_iff (g : R[X][X]) (n e D : ℕ)
    (ψ : MvPolynomial (Bool × Fin n × Fin (D + 1)) R →+* B) :
    facIdeal g n e D ≤ RingHom.ker ψ ↔
      g.map (mapRingHom (ψ.comp MvPolynomial.C)) =
        gp e D (ex (ψ ∘ MvPolynomial.X) false) * gp (n - e) D (ex (ψ ∘ MvPolynomial.X) true) := by
  have hex : ∀ b, (fun i j => ψ (ex MvPolynomial.X b i j)) = ex (ψ ∘ MvPolynomial.X) b := by
    intro b; funext i j; simp only [ex]; split_ifs <;> simp
  have hmap : (facPoly g n e D).map (mapRingHom ψ) = g.map (mapRingHom (ψ.comp MvPolynomial.C)) -
      gp e D (ex (ψ ∘ MvPolynomial.X) false) * gp (n - e) D (ex (ψ ∘ MvPolynomial.X) true) := by
    simp only [facPoly, Polynomial.map_sub, Polynomial.map_mul, map_gp, hex, Polynomial.map_map,
      Polynomial.mapRingHom_comp]
  rw [facIdeal, Ideal.span_le, Set.range_subset_iff, ← sub_eq_zero, ← hmap]
  constructor
  · intro H; ext i j; simpa [coeff_map] using H (i, j)
  · intro H ij
    have := congrArg (fun p => (p.coeff ij.1).coeff ij.2) H
    simpa [coeff_map] using this

end Ideal

section Main

/-- Specialization: if `φ s ≠ 0` for some constant `s` in the ideal, there is no factorization. -/
lemma not_factor_of_C_mem {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (g : R[X][X])
    {n e D : ℕ} (he : e ≤ n) {s : R} (hs : MvPolynomial.C s ∈ facIdeal g n e D) (hφ : φ s ≠ 0)
    {f h : K[X][X]} (hf : f.Monic) (hh : h.Monic) (hfe : f.natDegree = e)
    (hhe : h.natDegree = n - e) (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hhD : ∀ i, (h.coeff i).natDegree ≤ D) (hfh : f * h = g.map (mapRingHom φ)) : False := by
  let x : Bool × Fin n × Fin (D + 1) → K := fun p =>
    (((if p.1 then h else f).coeff p.2.1).coeff p.2.2)
  let ψ := MvPolynomial.eval₂Hom φ x
  have hC : ψ.comp MvPolynomial.C = φ := MvPolynomial.eval₂Hom_comp_C φ x
  have hX : ψ ∘ MvPolynomial.X = x := funext fun p => MvPolynomial.eval₂Hom_X' φ x p
  have hle : facIdeal g n e D ≤ RingHom.ker ψ := by
    rw [facIdeal_le_ker_iff, hC, hX, ← hfh,
      gp_congr (a' := fun i j => (f.coeff i).coeff j), gp_of hf hfe hfD,
      gp_congr (a' := fun i j => (h.coeff i).coeff j), gp_of hh hhe hhD]
    · intro i hi j hj
      simp [ex, x, show i < n by omega, hj]
    · intro i hi j hj
      simp [ex, x, show i < n by omega, hj]
  have := hle hs
  rw [RingHom.mem_ker] at this
  exact hφ (by simpa [ψ] using this)

/-- Generic step (Nullstellensatz): the ideal of factorizations contains a nonzero constant. -/
lemma exists_C_mem {R : Type*} [CommRing R] [IsDomain R]
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (hinj : Function.Injective (algebraMap R Ω)) (g : R[X][X]) {n e D : ℕ}
    (he0 : 0 < e) (hen : e < n)
    (hirr : ∀ f h : Polynomial (Polynomial Ω), f.Monic → h.Monic → f * h = g.map (mapRingHom (algebraMap R Ω)) →
      f.natDegree = 0 ∨ h.natDegree = 0) :
    ∃ s : R, s ≠ 0 ∧ MvPolynomial.C s ∈ facIdeal g n e D := by
  classical
  set σ := Bool × Fin n × Fin (D + 1)
  let L := FractionRing R
  haveI : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr hinj
  letI : Algebra L Ω := FractionRing.liftAlgebra R Ω
  haveI : IsScalarTower R L Ω := FractionRing.isScalarTower_liftAlgebra R Ω
  letI : Algebra (MvPolynomial σ R) (MvPolynomial σ L) := MvPolynomial.algebraMvPolynomial
  let J : Ideal (MvPolynomial σ L) :=
    (facIdeal g n e D).map (algebraMap (MvPolynomial σ R) (MvPolynomial σ L))
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    letI : Field (MvPolynomial σ L ⧸ m) := Ideal.Quotient.field m
    haveI : Algebra.FiniteType L (MvPolynomial σ L ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L m) (Ideal.Quotient.mkₐ_surjective L m)
    haveI : Module.Finite L (MvPolynomial σ L ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing L _
    haveI : Algebra.IsAlgebraic L (MvPolynomial σ L ⧸ m) := Algebra.IsAlgebraic.of_finite L _
    haveI : Module.IsTorsionFree L (MvPolynomial σ L ⧸ m) := inferInstance
    haveI : Module.IsTorsionFree L Ω := inferInstance
    let ι : MvPolynomial σ L ⧸ m →ₐ[L] Ω := IsAlgClosed.lift
    let ψ : MvPolynomial σ R →+* Ω := (ι : MvPolynomial σ L ⧸ m →+* Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ L)))
    have hle : facIdeal g n e D ≤ RingHom.ker ψ := by
      intro r hr
      rw [RingHom.mem_ker]
      have : algebraMap (MvPolynomial σ R) (MvPolynomial σ L) r ∈ m :=
        hJm (Ideal.mem_map_of_mem _ hr)
      simp only [ψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 this, map_zero]
    have hC : ψ.comp MvPolynomial.C = algebraMap R Ω := by
      ext r
      have h1 : Ideal.Quotient.mk m (MvPolynomial.C (algebraMap R L r)) =
          algebraMap L (MvPolynomial σ L ⧸ m) (algebraMap R L r) := rfl
      simp only [ψ, RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C, h1]
      rw [RingHom.coe_coe, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    rw [facIdeal_le_ker_iff, hC] at hle
    rcases hirr _ _ (gp_monic _ _ _) (gp_monic _ _ _) hle.symm with h | h <;>
      rw [gp_natDegree] at h <;> omega
  have h1 : (1 : MvPolynomial σ L) ∈ J := hJ ▸ Submodule.mem_top
  obtain ⟨⟨⟨y, hy⟩, ⟨c, hc⟩⟩, hyc⟩ :=
    (IsLocalization.mem_map_algebraMap_iff ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ L)).1 h1
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.1 hc
  refine ⟨s, nonZeroDivisors.ne_zero hs, ?_⟩
  have hinjL : Function.Injective (algebraMap (MvPolynomial σ R) (MvPolynomial σ L)) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R L)
  rw [one_mul] at hyc
  convert hy using 1
  exact hinjL hyc

end Main

end KLOS.HilbertRatFunc.NoetherAux

end
