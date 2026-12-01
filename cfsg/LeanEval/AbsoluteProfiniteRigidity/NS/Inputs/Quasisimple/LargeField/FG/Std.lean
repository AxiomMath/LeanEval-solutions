module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Torus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.F4G2Even

/-!
# Node `lf-FG-std`: the standard classes are `ActForm`

* `exactNormalAut τ K 1 σ 0` (`F4`, `G2`; `exactPerm = 1`) has `b = false`;
* `ReeTag.finiteExceptionalAut ^ k` (`F4` in char 2, `G2` in char 3): even powers are Frobenius
  powers, odd powers are `x_i(c) ↦ x_{perm i}(c^{exponent i · p^j})`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.FG

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  NikolovSegal.Quasisimple.LargeField.E

theorem fg_perm_invol (t : ReeTag) (j : Fin t.tag.rank) : t.perm (t.perm j) = j := by
  cases t <;> (revert j; decide)

/-- Frobenius power as a ring automorphism of a finite field. -/
def fg_frob (K : Type) [Field K] [Finite K] (p n : ℕ) [Fact p.Prime] [CharP K p] : K ≃+* K :=
  RingEquiv.ofBijective (iterateFrobenius K p n)
    (Finite.injective_iff_bijective.1 (iterateFrobenius K p n).injective)

theorem fg_frob_apply (K : Type) [Field K] [Finite K] (p n : ℕ) [Fact p.Prime] [CharP K p] (c : K) :
    fg_frob K p n c = c ^ p ^ n := by
  simp [fg_frob, iterateFrobenius_def]

theorem fg_actForm_exactNormalAut (τ : Tag) (hτ : τ = .F4 ∨ τ = .G2) (K : Type) [Field K]
    (P : Equiv.Perm (Fin τ.rank)) (σ : K ≃+* K) :
    fg_ActForm τ K P (exactNormalAut τ K 1 σ 0) := by
  refine ⟨false, fun _ _ => 1, fun _ => σ, fun sg j t => ?_⟩
  cases sg
  · have := exactNormalAut_adjX (τ := τ) (K := K) 1 σ 0 j t
    have hp : exactPerm τ 0 = 1 := by rcases hτ with rfl | rfl <;> rfl
    simpa [rootElt, hp] using this
  · have := exactNormalAut_adjY (τ := τ) (K := K) 1 σ 0 j t
    have hp : exactPerm τ 0 = 1 := by rcases hτ with rfl | rfl <;> rfl
    simpa [rootElt, hp] using this

theorem fg_actForm_exceptional (t : ReeTag) (K : Type) [Field K] [Finite K] [CharP K t.prime]
    (k : ℕ) : fg_ActForm t.tag K t.perm (t.finiteExceptionalAut K ^ k) := by
  haveI : Fact t.prime.Prime := ⟨by cases t <;> norm_num [ReeTag.prime]⟩
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · refine ⟨false, fun _ _ => 1, fun _ => fg_frob K t.prime j, fun sg i c => ?_⟩
    rw [finiteExceptionalAut_pow_two_mul]
    cases sg
    · simpa [rootElt, fg_frob_apply, adjX, xElement] using
        ReeTag.finiteFrobeniusAut_pow_xElement (t := t) (K := K) j i c
    · simpa [rootElt, fg_frob_apply, adjY, yElement] using
        ReeTag.finiteFrobeniusAut_pow_yElement (t := t) (K := K) j i c
  · refine ⟨true, fun _ _ => 1,
      fun i => fg_frob K t.prime (j + if i ∈ t.longSet then 0 else 1), fun sg i c => ?_⟩
    have hexp : ∀ c : K, (c ^ t.exponent i) ^ t.prime ^ j =
        c ^ t.prime ^ (j + if i ∈ t.longSet then 0 else 1) := by
      intro c
      unfold ReeTag.exponent
      split_ifs <;> simp [← pow_mul, pow_succ, mul_comm]
    cases sg
    · have e : (t.finiteExceptionalAut K ^ (2 * j + 1)) (xElement i c) =
          xElement (t.perm i) (c ^ (t.exponent i * t.prime ^ j)) := by
        rw [pow_succ, MulAut.mul_apply, ReeTag.finiteExceptionalAut_xElement,
          finiteExceptionalAut_pow_two_mul, ReeTag.finiteFrobeniusAut_pow_xElement, ← pow_mul]
      simpa [rootElt, fg_frob_apply, adjX, xElement, ← hexp, ← pow_mul] using e
    · have e : (t.finiteExceptionalAut K ^ (2 * j + 1)) (yElement i c) =
          yElement (t.perm i) (c ^ (t.exponent i * t.prime ^ j)) := by
        rw [pow_succ, MulAut.mul_apply, ReeTag.finiteExceptionalAut_yElement,
          finiteExceptionalAut_pow_two_mul, ReeTag.finiteFrobeniusAut_pow_yElement, ← pow_mul]
      simpa [rootElt, fg_frob_apply, adjY, yElement, ← hexp, ← pow_mul] using e

end NikolovSegal.Quasisimple.LargeField.FG
