module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.Tactic.LinearCombination.Lemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.HilbertProofs.AlgGeneric

set_option maxSynthPendingDepth 3

/-!
# Primes over `X - c` via the generator

Given the generator `θ` with minimal polynomial `F` (over `k[X]`) from `AlgGeneric`, and `c : k`
such that `F(c, ·)` is irreducible and `g(c) ≠ 0`, the primes of `B` containing `X - c`
correspond to divisors of `F`; in particular there is exactly one such prime.

## Main results
* `KLOS.Link.Lift.HP.mem_prime_iff_dvd` : membership of an element in a prime containing `ψ - c`,
  described in terms of `θ`.
* `KLOS.Link.Lift.HP.exists_unique_prime` : under irreducibility of the specialised polynomial,
  exactly one prime of `B` contains `algebraMap (X - C c)`.
-/

@[expose] public noncomputable section
namespace KLOS.Link.Lift.HP
open Polynomial

section Spec
variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k[X] B]

/-- Key description of a prime containing `ψ - c`, in terms of the generator `θ`. -/
theorem mem_prime_iff_dvd {θ : B} {F : k[X][X]} {g : k[X]} {c : k}
    (hF : Irreducible (F.map (evalRingHom c))) (hθ : aeval θ F = 0) (hgc : g.eval c ≠ 0)
    (p : Ideal B) [hp : p.IsPrime] (hpc : algebraMap k[X] B (X - C c) ∈ p)
    (b : B) (n : ℕ) (P : k[X][X]) (hP : aeval θ P = algebraMap k[X] B g ^ n * b) :
    b ∈ p ↔ F.map (evalRingHom c) ∣ P.map (evalRingHom c) := by
  classical
  let π : B →+* B ⧸ p := Ideal.Quotient.mk p
  let ι : k[X] →+* B := algebraMap k[X] B
  let κ : k →+* B ⧸ p := (π.comp ι).comp C
  let θb : B ⧸ p := π θ
  let ε : k[X] →+* B ⧸ p := eval₂RingHom κ θb
  have hcomp : π.comp ι = κ.comp (evalRingHom c) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [κ]
    · have : π (ι (X - C c)) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hpc
      rw [map_sub, map_sub, sub_eq_zero] at this
      simpa [κ] using this
  have key : ∀ Q : k[X][X], π (aeval θ Q) = ε (Q.map (evalRingHom c)) := by
    intro Q
    have h1 : aeval θ Q = eval₂ ι θ Q := rfl
    rw [h1, hom_eval₂, hcomp]
    show _ = eval₂ κ θb (Q.map (evalRingHom c))
    rw [eval₂_map]
  have hFc : ε (F.map (evalRingHom c)) = 0 := by
    rw [← key, hθ, map_zero]
  have hmax : (Ideal.span {F.map (evalRingHom c)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hF
  have hne : RingHom.ker ε ≠ ⊤ := RingHom.ker_ne_top ε
  have hle : Ideal.span {F.map (evalRingHom c)} ≤ RingHom.ker ε := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hFc
  have hker := hmax.eq_of_le hne hle
  have hu : IsUnit (π (ι g)) := by
    have := RingHom.congr_fun hcomp g
    simp only [RingHom.comp_apply, coe_evalRingHom] at this
    rw [this]
    exact (Ne.isUnit hgc).map κ
  have hb : π b = 0 ↔ ε (P.map (evalRingHom c)) = 0 := by
    have h2 : π (aeval θ P) = π (ι g) ^ n * π b := by rw [hP, map_mul, map_pow]
    rw [← key, h2]
    exact ((hu.pow n).mul_right_eq_zero).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, hb, ← RingHom.mem_ker, ← hker, Ideal.mem_span_singleton]

theorem exists_unique_prime {θ : B} {F : k[X][X]} {g : k[X]} {c : k}
    (hF : Irreducible (F.map (evalRingHom c))) (hθ : aeval θ F = 0) (hgc : g.eval c ≠ 0)
    (hgen : ∀ b : B, ∃ (n : ℕ) (P : k[X][X]), aeval θ P = algebraMap k[X] B g ^ n * b)
    (hker : ∀ h : k[X][X], aeval θ h = 0 → F ∣ h) :
    ∃! p : PrimeSpectrum B, algebraMap k[X] B (X - C c) ∈ p.asIdeal := by
  classical
  have hex : ∃ p : Ideal B, p.IsPrime ∧ algebraMap k[X] B (X - C c) ∈ p := by
    by_contra hcon
    push Not at hcon
    have hspan : Ideal.span {algebraMap k[X] B (X - C c)} = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      exact hcon m hm.isPrime (hle (Ideal.mem_span_singleton_self _))
    obtain ⟨u, hu⟩ : ∃ u, algebraMap k[X] B (X - C c) * u = 1 := by
      have h1 : (1 : B) ∈ Ideal.span {algebraMap k[X] B (X - C c)} := hspan ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton'] at h1
      obtain ⟨a, ha⟩ := h1
      exact ⟨a, by rw [mul_comm]; exact ha⟩
    obtain ⟨n, P, hP⟩ := hgen u
    have h0 : aeval θ ((C (X - C c) : k[X][X]) * P - C (g ^ n)) = 0 := by
      rw [map_sub, map_mul, aeval_C, aeval_C, hP, map_pow]
      linear_combination (algebraMap k[X] B g ^ n) * hu
    obtain ⟨R, hR⟩ := hker _ h0
    have h2 := congrArg (Polynomial.map (evalRingHom c)) hR
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom,
      eval_sub, eval_X, eval_C, sub_self, map_zero, zero_mul, zero_sub, Polynomial.map_pow, eval_pow] at h2
    have h3 : F.map (evalRingHom c) ∣ C (g.eval c ^ n) := by
      exact ⟨-(map (evalRingHom c) R), by rw [mul_neg, ← h2, neg_neg]⟩
    have h4 : IsUnit (C (g.eval c ^ n) : k[X]) := Polynomial.isUnit_C.mpr (IsUnit.pow n (Ne.isUnit hgc))
    exact hF.not_isUnit (isUnit_of_dvd_unit h3 h4)
  obtain ⟨p, hp, hpc⟩ := hex
  refine ⟨⟨p, hp⟩, hpc, fun q hq => ?_⟩
  ext b
  obtain ⟨n, P, hP⟩ := hgen b
  have hq' : q.asIdeal.IsPrime := q.isPrime
  show b ∈ q.asIdeal ↔ b ∈ p
  rw [mem_prime_iff_dvd hF hθ hgc q.asIdeal hq b n P hP,
    mem_prime_iff_dvd hF hθ hgc p hpc b n P hP]

end Spec
end KLOS.Link.Lift.HP
end
