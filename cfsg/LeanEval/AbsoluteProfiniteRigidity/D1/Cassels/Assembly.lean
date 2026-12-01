module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Hensel
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Schur
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Independence
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Field
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Cube
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Basis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Cassels: assembly over an arbitrary field of characteristic `0` containing a cube root of unity

Combines the field-theoretic part, the Hensel step, Schur's theorem and the algebraically independent
`p`-adic specialisation into `exists_padic_embedding_aux`: a finitely generated subring containing a
primitive cube root of unity embeds into `ℤ_[p]` with `p ≡ 1 (mod 3)`. Feeds the main theorem in
`Cassels.lean` (BMRS Lemma 4.2 replacement).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Polynomial

/-- Cassels embedding for a finite set `S` in a field `E` containing a primitive cube root of unity `w ∈ S`: `ℤ[S]` embeds in `ℤ_[p]` for some prime `p ≡ 1 (mod 3)`. -/
theorem exists_padic_embedding_aux (E : Type) [Field E] [CharZero E] (S : Finset E) (w : E)
    (hwS : w ∈ S) (hw : w ^ 2 + w + 1 = 0) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p % 3 = 1 ∧
      ∃ θ : Subring.closure (S : Set E) →+* ℤ_[p], Function.Injective θ := by
  classical
  obtain ⟨u, huS, hind, halg⟩ := exists_alg_indep_basis E S
  let ι := ↥u
  haveI : Finite ι := ((Finset.finite_toSet S).subset huS).to_subtype
  let A := MvPolynomial ι ℤ
  let t : ι → E := Subtype.val
  let φ : A →+* E := (MvPolynomial.aeval t : A →ₐ[ℤ] E).toRingHom
  have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
  letI : Algebra A E := φ.toAlgebra
  haveI : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).2 hφ
  letI : Algebra (FractionRing A) E := FractionRing.liftAlgebra A E
  haveI : IsScalarTower A (FractionRing A) E := inferInstance
  haveI : CharZero (FractionRing A) := (RingHom.charZero_iff
    (algebraMap (FractionRing A) E).injective).2 inferInstance
  have hS : ∀ x ∈ S, IsAlgebraic (FractionRing A) x := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := exists_mvPolynomial_relation E t hind x (halg x hx)
    rw [← IsFractionRing.isAlgebraic_iff A (FractionRing A) E]
    refine ⟨g, hg, ?_⟩
    rw [Polynomial.aeval_def]
    exact hgx
  obtain ⟨N, hN, f, U, V, hlc, hdeg, hbez, key⟩ := cassels_data A (FractionRing A) E S hS
  obtain ⟨t0, ht0⟩ : ∃ t0 : ι → ℤ, MvPolynomial.eval t0 N ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (MvPolynomial.funext (fun x => by simpa using h x))
  let e : A →+* ℤ := MvPolynomial.eval t0
  have heN : e N ≠ 0 := ht0
  have hdegf : 0 < (f.map e).natDegree := by
    have hl : e f.leadingCoeff ≠ 0 := fun h => heN (by
      obtain ⟨c, hc⟩ := hlc
      rw [hc, map_mul, h, zero_mul])
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero e hl]; exact hdeg
  obtain ⟨p, hp, hMp, n, hn⟩ := exists_prime_gt_dvd_eval (f.map e) hdegf ((e N).natAbs + 3)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, hτ, hτinj⟩ := exists_tau p ι t0
  let ε : A →+* ℤ_[p] := (MvPolynomial.aeval τ : A →ₐ[ℤ] ℤ_[p]).toRingHom
  have hεinj : Function.Injective ε := hτinj
  have hc : ∀ a, PadicInt.toZMod (ε a) = ((e a : ℤ) : ZMod p) := by
    intro a
    have : (PadicInt.toZMod : ℤ_[p] →+* ZMod p).comp ε = (Int.castRingHom (ZMod p)).comp e := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ε, e]
      · intro i; simp [ε, e, hτ]
    exact RingHom.congr_fun this a
  have hpN : ¬ (p : ℤ) ∣ e N := by
    intro h
    have h1 : p ∣ (e N).natAbs := Int.natCast_dvd.1 h
    have := Nat.le_of_dvd (Int.natAbs_pos.2 heN) h1
    omega
  obtain ⟨ρ, hρ⟩ := exists_root_of_hensel p ε e hc f U V N hbez hpN n hn
  have hunit : IsUnit (ε N) := by
    rw [PadicInt.isUnit_iff]
    by_contra hne
    have h1 : ‖ε N‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
    rw [← padicInt_toZMod_eq_zero_iff, hc, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact hpN (by exact_mod_cast h1)
  obtain ⟨θ, hθ⟩ := key p ε hεinj hunit ρ hρ
  refine ⟨p, ⟨hp⟩, ?_, θ, hθ⟩
  have hp3 : 3 < p := by omega
  apply mod_three_of_cube_root p hp3 (θ ⟨w, Subring.subset_closure hwS⟩)
  have hz : (⟨w, Subring.subset_closure hwS⟩ : Subring.closure (S : Set E)) ^ 2 +
      ⟨w, Subring.subset_closure hwS⟩ + 1 = 0 := Subtype.ext (by simpa using hw)
  rw [← map_pow, ← map_add, ← map_one θ, ← map_add, hz, map_zero]

end AbsoluteProfiniteRigidity.Submission.D1
