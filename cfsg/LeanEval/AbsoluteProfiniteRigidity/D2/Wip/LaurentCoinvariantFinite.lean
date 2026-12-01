module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Finiteness.Nakayama

@[expose] public section

open Polynomial

namespace AbsoluteProfiniteRigidity
namespace LaurentCoinvariant

variable {k : Type*} [Field k]

/-- A monic polynomial relation makes a Laurent quotient finite over the coefficient field. -/
theorem finite_quotient_map_span {p : k[X]} (hp : p.Monic) :
    Module.Finite k
      (LaurentPolynomial k ⧸ (Ideal.span {p}).map
        (algebraMap k[X] (LaurentPolynomial k))) := by
  let I : Ideal k[X] := Ideal.span {p}
  let A := k[X] ⧸ I
  let B := LaurentPolynomial k ⧸ I.map (algebraMap k[X] (LaurentPolynomial k))
  let : Module.Finite k A := hp.finite_quotient
  let : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have hs : Function.Surjective (algebraMap A B) :=
    IsArtinianRing.localization_surjective
      (Algebra.algebraMapSubmonoid A (Submonoid.powers (X : k[X]))) B
  exact Module.Finite.of_surjective
    (Ideal.quotientMapₐ _ (Polynomial.toLaurentAlg : k[X] →ₐ[k] LaurentPolynomial k)
      Ideal.le_comap_map).toLinearMap hs

/-- Nakayama supplies an annihilator whose value at one is one. -/
theorem exists_annihilator_eval_one {M : Type*} [AddCommGroup M]
    [Module (LaurentPolynomial k) M] [Module.Finite (LaurentPolynomial k) M]
    (h : Function.Surjective (fun m : M => ((LaurentPolynomial.T 1 : LaurentPolynomial k) - 1) • m)) :
    ∃ r : LaurentPolynomial k,
      LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ) r = 1 ∧ ∀ m : M, r • m = 0 := by
  let I : Ideal (LaurentPolynomial k) := Ideal.span {(LaurentPolynomial.T 1 : LaurentPolynomial k) - 1}
  have htop : (⊤ : Submodule (LaurentPolynomial k) M) ≤ I • ⊤ := by
    intro m _
    obtain ⟨n, rfl⟩ := h m
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) (Submodule.mem_top)
  obtain ⟨r, hr, hz⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
      Module.Finite.fg_top htop
  refine ⟨r, ?_, fun m => hz m (Submodule.mem_top)⟩
  have hI : I ≤ RingHom.ker (LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ)) := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simp
  have he := hI hr
  simpa [RingHom.mem_ker, map_sub, sub_eq_zero] using he

/-- Finite Laurent modules with a nonzero common annihilator are finite-dimensional. -/
theorem finite_of_nonzero_annihilator {M : Type*} [AddCommGroup M]
    [Module k M] [Module (LaurentPolynomial k) M]
    [IsScalarTower k (LaurentPolynomial k) M]
    [Module.Finite (LaurentPolynomial k) M]
    {r : LaurentPolynomial k} (hr : r ≠ 0) (hz : ∀ m : M, r • m = 0) :
    Module.Finite k M := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow r
  have hp0 : p ≠ 0 := by
    intro h
    have hzero : r * LaurentPolynomial.T (n : ℤ) = 0 := by simpa [h] using hp.symm
    exact hr ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.mp hzero)
  let q : k[X] := p * C p.leadingCoeff⁻¹
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp0
  let J : Ideal (LaurentPolynomial k) :=
    (Ideal.span {q}).map (algebraMap k[X] (LaurentPolynomial k))
  have hJ : J ≤ Module.annihilator (LaurentPolynomial k) M := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    change Polynomial.toLaurent q ∈ Module.annihilator (LaurentPolynomial k) M
    rw [Module.mem_annihilator]
    change ∀ m : M, Polynomial.toLaurent q • m = 0
    intro m
    rw [show Polynomial.toLaurent q = Polynomial.toLaurent p *
      Polynomial.toLaurent (C p.leadingCoeff⁻¹) from map_mul _ _ _, hp, mul_smul, mul_smul]
    exact hz _
  have ht : Module.IsTorsionBySet (LaurentPolynomial k) M J :=
    (Module.isTorsionBySet_iff_subset_annihilator _ _).mpr hJ
  let : Module (LaurentPolynomial k ⧸ J) M := ht.module
  let : Module.Finite k (LaurentPolynomial k ⧸ J) := finite_quotient_map_span hq
  let : Module.Finite (LaurentPolynomial k ⧸ J) M :=
    Module.Finite.of_surjective ht.semilinearMap Function.surjective_id
  exact Module.Finite.trans (LaurentPolynomial k ⧸ J) M

/-- Vanishing `(T - 1)` coinvariants force a finite Laurent module to be finite over `k`. -/
theorem finite_of_surjective_sub_one {M : Type*} [AddCommGroup M]
    [Module k M] [Module (LaurentPolynomial k) M]
    [IsScalarTower k (LaurentPolynomial k) M]
    [Module.Finite (LaurentPolynomial k) M]
    (h : Function.Surjective
      (fun m : M => ((LaurentPolynomial.T 1 : LaurentPolynomial k) - 1) • m)) :
    Module.Finite k M := by
  obtain ⟨r, he, hz⟩ := exists_annihilator_eval_one h
  apply finite_of_nonzero_annihilator (r := r) _ hz
  intro hr
  simp [hr] at he

/-- Quotient formulation using the image of multiplication by `T - 1`. -/
theorem finite_of_subsingleton_coinvariants {M : Type*} [AddCommGroup M]
    [Module k M] [Module (LaurentPolynomial k) M]
    [IsScalarTower k (LaurentPolynomial k) M]
    [Module.Finite (LaurentPolynomial k) M]
    [Subsingleton (M ⧸ (LinearMap.lsmul (LaurentPolynomial k) M
      (LaurentPolynomial.T 1 - 1)).range)] : Module.Finite k M := by
  apply finite_of_surjective_sub_one
  intro m
  have hm : m ∈ (LinearMap.lsmul (LaurentPolynomial k) M
      (LaurentPolynomial.T 1 - 1)).range :=
    (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  exact hm

/-- Quotient formulation using the ideal `(T - 1)`. -/
theorem finite_of_subsingleton_ideal_coinvariants {M : Type*} [AddCommGroup M]
    [Module k M] [Module (LaurentPolynomial k) M]
    [IsScalarTower k (LaurentPolynomial k) M]
    [Module.Finite (LaurentPolynomial k) M]
    [Subsingleton (M ⧸ (Ideal.span {(LaurentPolynomial.T 1 : LaurentPolynomial k) - 1} •
      (⊤ : Submodule (LaurentPolynomial k) M)))] : Module.Finite k M := by
  apply finite_of_surjective_sub_one
  intro m
  have hm : m ∈ Ideal.span {(LaurentPolynomial.T 1 : LaurentPolynomial k) - 1} •
      (⊤ : Submodule (LaurentPolynomial k) M) :=
    (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨n, _, hn⟩ := hm
  exact ⟨n, hn⟩

end LaurentCoinvariant
end AbsoluteProfiniteRigidity
