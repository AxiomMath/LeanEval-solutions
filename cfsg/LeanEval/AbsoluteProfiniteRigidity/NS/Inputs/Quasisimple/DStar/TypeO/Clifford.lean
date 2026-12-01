module

public import CFSG.LieType.Universal.SpinOmega.Center
public import CFSG.ClassicalGroups.Orthogonal.Models
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.Witness

/-!
# `δ*`, orthogonal types: `-1` is a commutator in `Spin(Q)` (node `qs-dstar-typeO-negone`)

For three pairwise orthogonal vectors `a, b, c` with `Q = 1`: `x = ι a ι b`, `y = ι b ι c` lie in
`Spin(Q)` and `xy = -yx`, so `⁅x, y⁆ = -1`.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeO

open CliffordAlgebra CFSG.LieType.Universal.Spin
open scoped commutatorElement

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

theorem ι_mul_ι_swap {a b : V} (h : QuadraticMap.polar Q a b = 0) :
    ι Q a * ι Q b = - (ι Q b * ι Q a) := by
  have := ι_mul_ι_add_swap (Q := Q) a b
  rw [h, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this

theorem ι_mul_self {a : V} : ι Q a * ι Q a = algebraMap K _ (Q a) := ι_sq_scalar Q a

theorem star_ι_mul_ι {a b : V} : star (ι Q a * ι Q b) = ι Q b * ι Q a := by
  rw [star_mul, star_ι, star_ι, neg_mul_neg]

theorem mem_spin_ι_ι {a b : V} (ha : Q a = 1) (hb : Q b = 1) : ι Q a * ι Q b ∈ spinGroup Q := by
  have hs : ∀ {v : V}, Q v = 1 → ι Q v * ι Q v = 1 := by
    intro v hv; rw [ι_mul_self, hv]; simp
  have hu : ∀ {v : V}, Q v = 1 → ∃ u : (CliffordAlgebra Q)ˣ, (u : CliffordAlgebra Q) = ι Q v ∧
      u ∈ lipschitzGroup Q := by
    intro v hv
    exact ⟨⟨ι Q v, ι Q v, hs hv, hs hv⟩, rfl, Subgroup.subset_closure ⟨v, rfl⟩⟩
  obtain ⟨ua, hua, hual⟩ := hu ha
  obtain ⟨ub, hub, hubl⟩ := hu hb
  rw [spinGroup.mem_iff, pinGroup.mem_iff]
  refine ⟨⟨⟨ua * ub, Subgroup.mul_mem _ hual hubl, ?_⟩, ?_⟩, ι_mul_ι_mem_evenOdd_zero Q a b⟩
  · simp [hua, hub]
  · show star (ι Q a * ι Q b) * (ι Q a * ι Q b) = 1 ∧ (ι Q a * ι Q b) * star (ι Q a * ι Q b) = 1
    rw [star_ι_mul_ι]
    constructor
    · calc ι Q b * ι Q a * (ι Q a * ι Q b) = ι Q b * (ι Q a * ι Q a) * ι Q b := by noncomm_ring
        _ = 1 := by rw [hs ha, mul_one, hs hb]
    · calc ι Q a * ι Q b * (ι Q b * ι Q a) = ι Q a * (ι Q b * ι Q b) * ι Q a := by noncomm_ring
        _ = 1 := by rw [hs hb, mul_one, hs ha]

theorem negOne_commutator {a b c : V} (ha : Q a = 1) (hb : Q b = 1) (hc : Q c = 1)
    (hab : QuadraticMap.polar Q a b = 0) (hbc : QuadraticMap.polar Q b c = 0)
    (hac : QuadraticMap.polar Q a c = 0) (hQ : Q ≠ 0) :
    ∃ x y : spinGroup Q, ⁅x, y⁆ = spinGroup.negOne Q hQ := by
  refine ⟨⟨_, mem_spin_ι_ι ha hb⟩, ⟨_, mem_spin_ι_ι hb hc⟩, ?_⟩
  apply NikolovSegal.Quasisimple.DStar.TypeA.commutatorElement_eq_of_mul_eq
  apply Subtype.ext
  simp only [Submonoid.coe_mul, spinGroup.coe_negOne]
  change ι Q a * ι Q b * (ι Q b * ι Q c) = -1 * (ι Q b * ι Q c * (ι Q a * ι Q b))
  have s1 : ι Q a * ι Q b = -(ι Q b * ι Q a) := ι_mul_ι_swap hab
  have s2 : ι Q c * ι Q a = -(ι Q a * ι Q c) := ι_mul_ι_swap (by rw [QuadraticMap.polar_comm]; exact hac)
  have s3 : ι Q c * ι Q b = -(ι Q b * ι Q c) := ι_mul_ι_swap (by rw [QuadraticMap.polar_comm]; exact hbc)
  have hbb : ι Q b * ι Q b = 1 := by rw [ι_mul_self, hb]; simp
  have k1 : ι Q c * (ι Q a * ι Q b) = ι Q b * (ι Q c * ι Q a) := by
    rw [s1, mul_neg, ← mul_assoc, s3, neg_mul, neg_neg, mul_assoc]
  have lhs : ι Q a * ι Q b * (ι Q b * ι Q c) = ι Q a * ι Q c := by
    rw [mul_assoc, ← mul_assoc (ι Q b), hbb, one_mul]
  have rhs : ι Q b * ι Q c * (ι Q a * ι Q b) = - (ι Q a * ι Q c) := by
    rw [mul_assoc, k1, ← mul_assoc, hbb, one_mul, s2]
  rw [lhs, rhs]; simp

open CFSG.ClassicalGroups.Orthogonal

/-- the unit vector `e + f` of a hyperbolic pair -/
def sumVec (P : HypPair Q) : V := P.e + P.f

theorem Q_sumVec (P : HypPair Q) : Q (sumVec P) = 1 := by
  rw [sumVec, QuadraticMap.map_add Q, P.Q_e, P.Q_f, P.polar_ef]; simp

theorem polar_sumVec {P P' : HypPair Q} (h : P.Orth P') :
    QuadraticMap.polar Q (sumVec P) (sumVec P') = 0 := by
  simp only [sumVec, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, h.ee, h.ef, h.fe,
    h.ff, add_zero]

theorem negOne_commutator_pairs {P1 P2 P3 : HypPair Q} (h12 : P1.Orth P2) (h23 : P2.Orth P3)
    (h13 : P1.Orth P3) (hQ : Q ≠ 0) :
    ∃ x y : spinGroup Q, ⁅x, y⁆ = spinGroup.negOne Q hQ :=
  negOne_commutator (Q_sumVec P1) (Q_sumVec P2) (Q_sumVec P3) (polar_sumVec h12) (polar_sumVec h23)
    (polar_sumVec h13) hQ

theorem negOne_mem_center (hQ : Q ≠ 0) : spinGroup.negOne Q hQ ∈ Subgroup.center (spinGroup Q) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  simp only [Submonoid.coe_mul, spinGroup.coe_negOne]
  simp

theorem le_zpowers_of_card_two {G : Type*} [Group G] {H : Subgroup G} {z : G}
    (hH : Nat.card H = 2) (hz : z ∈ H) (hz1 : z ≠ 1) (hz2 : z * z = 1) :
    H ≤ Subgroup.zpowers z := by
  haveI : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; norm_num)
  have hord : orderOf z = 2 := orderOf_eq_prime (by rwa [pow_two]) hz1
  have hle : Subgroup.zpowers z ≤ H := (Subgroup.zpowers_le).2 hz
  have : Subgroup.zpowers z = H := Subgroup.eq_of_le_of_card_ge hle (by
    rw [Nat.card_zpowers, hord, hH])
  rw [this]

end NikolovSegal.Quasisimple.DStar.TypeO
