module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.SS3.HasseCoeff
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.SS3.J
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.SS3.Same
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Ell.HasseInvariant
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Supersingular.Basic

set_option maxSynthPendingDepth 3

/-!
# `p ∣ a_E ⇒ j(E)` is supersingular (`RamanujanPetersson.supersingularJ`) (node C-SS3)
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Polynomial

theorem hasse_shortW_eq (p : ℕ) {K : Type*} [Field K] (a b : K) :
    (shortW a b).hasseInvariant p =
      (4 : K) ^ ((p - 1) / 2) * ((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).coeff (p - 1) := by
  have h : (shortW a b).Ψ₂Sq = C 4 * (X ^ 3 + C a * X + C b) := by
    simp only [WeierstrassCurve.Ψ₂Sq, shortW, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    simp only [map_mul, map_add, map_ofNat, map_zero, C_0]
    ring_nf
    simp
  rw [WeierstrassCurve.hasseInvariant, h, mul_pow, ← C_pow, coeff_C_mul]

/-- **Step (d).** If `p ∣ a_E` over `F_{pⁿ}` (`n ≥ 1`) then `j(E)` lies in `supersingularJ`. -/
theorem jShort_mem_ssJSetHasse {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p n : ℕ) [hp : Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ n) (hn : 1 ≤ n)
    (hp2 : p ≠ 2) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hdvd : (p : ℤ) ∣ traceFrob (shortW a b))
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p] [DecidableEq K] :
    jShort (algebraMap F K a) (algebraMap F K b) ∈ RamanujanPetersson.supersingularJ p K := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20)
    exact hp2 this
  haveI hell0 := shortW_isElliptic h2 a b h
  have hodd : Odd (Fintype.card F) := by
    rw [hcard]; exact (hp.out.odd_of_ne_two hp2).pow
  have hcast : ((traceFrob (shortW a b) : ℤ) : F) = 0 := (CharP.intCast_eq_zero_iff F p _).2 hdvd
  have hA := Ell.traceFrob_cast_eq_coeff hodd a b h
  rw [hcast] at hA
  have hH := coeff_p_sub_one_eq_zero p n hcard hn hp2 a b hA.symm
  set f : F →+* K := algebraMap F K with hf
  have hK : ((X ^ 3 + C (f a) * X + C (f b)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
    have e : (X ^ 3 + C (f a) * X + C (f b)) ^ ((p - 1) / 2) =
        ((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).map f := by
      simp [Polynomial.map_pow]
    rw [e, coeff_map, hH, map_zero]
  have hW0 : (shortW (f a) (f b)).hasseInvariant p = 0 := by
    rw [hasse_shortW_eq, hK, mul_zero]
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have hxK : 4 * f a ^ 3 + 27 * f b ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  haveI hell : (shortW (f a) (f b)).IsElliptic := shortW_isElliptic h2K _ _ hxK
  intro W hW hj
  have hj' : W.j = (shortW (f a) (f b)).j := by rw [hj, shortW_j]
  obtain ⟨C0, hC0⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W (shortW (f a) (f b)) hj'
  have := WeierstrassCurve.hasseInvariant_variableChange (p := p) W C0
  rw [hC0, hW0] at this
  have hu : ((C0.u⁻¹ : Kˣ) : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  exact (mul_eq_zero.1 this.symm).resolve_left hu

end RamanujanPetersson.SS3
