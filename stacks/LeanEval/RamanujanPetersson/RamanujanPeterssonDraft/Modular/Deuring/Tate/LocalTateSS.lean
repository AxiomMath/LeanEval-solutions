module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.EndIndex
public import Mathlib.RingTheory.ClassGroup.Basic
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.SSEnd
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.PrimePower
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.CRT

set_option maxSynthPendingDepth 3

/-!
# Local Tate and the class-group action for `t² < 4q` (nodes L10′-C, L-P-C)

Generalizations of L10′ / L-P from ordinary curves to every `E/F_q` with `a_E² < 4q`
(supersingular ones included): then `π ∉ ℤ`, `End_F(E)` (TauCeti `Hom W W`) is commutative of
`ℤ`-rank 2, an order in `ℚ(π)` (Waterhouse Thm 4.2 / §5), and the saturation argument of L10′
(`β` killing `E[N]` ⇒ `β ∈ N·End_F(E)`) gives `E[N]` cyclic over `End_F(E)` for `p ∤ N`.
Used by the supersingular lower bounds L-SS1, L-SS2 (opus-G).
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- **Node L10′-C1.** For `a_E² < 4q`, `End_F(E)` is commutative. -/
theorem hom_mul_comm_of_sq_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (α β : TauCeti.Isogeny.Hom W.toAffine W.toAffine) : α * β = β * α := by
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
    rwa [Nat.card_eq_fintype_card]
  exact SS.hom_mul_comm W (SS.frobenius_notMem_range_of_sq_lt W ht') α β

/-- **Node L10′-C2.** For `a_E² < 4q`, `End_F(E)` has `ℤ`-rank `2`. -/
theorem finrank_hom_of_sq_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    Module.finrank ℤ (TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 2 := by
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := by
    rwa [Nat.card_eq_fintype_card]
  exact SS.finrank_hom W (SS.frobenius_notMem_range_of_sq_lt W ht')

/-- **Node L10′-C.** For `a_E² < 4q` and `p ∤ N`, `E(F̄)[N]` is a cyclic `End_F(E)`-module. -/
theorem exists_generator_torsion_of_sq_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) (N : ℕ) (hN0 : 0 < N)
    (hN : N.Coprime p) [DecidableEq (AlgebraicClosure F)] :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W ht ℓ hne (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩

/-- `End_F(E)` as a commutative ring when `a_E² < 4q`. -/
abbrev commEnd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    CommRing (TauCeti.Isogeny.Hom W.toAffine W.toAffine) :=
  { (inferInstance : Ring (TauCeti.Isogeny.Hom W.toAffine W.toAffine)) with
    mul_comm := hom_mul_comm_of_sq_lt W ht }

-- Node L-P-C (`card_classGroup_le_of_sq_lt`) lives in `Lower/FreeActionSS.lean`.

end RamanujanPetersson
