module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.Exist
public import CFSG.Milestones.CL_LIT_Monster_existence_Griess_Conway
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.FixedFreeRank

/-!
# Uniqueness of the classes 5A and 3C (generic part and 5A)

From `MonsterExistenceStatement G`: if `α` is a 2A involution inverting `y` with `y^(2m+1) = 1`,
then `β = α y` is again 2A and `y = α β` lies in one of the nine "suborbit" classes `c i`, with
`C(α) ∩ C(β)` of the matching Norton shape (`TwoPointShape`).  For `y` of order 5 this forces the class
`c 7`; transported along `eG : MGriess ≃* Gmat` this gives `is5A_conj`.
(After dc11a2f2's `fiveA_conj`, MLoc/L5B/FiveClass.lean.)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Uniq

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

theorem orderOf_eq_of_conj' {X : Type*} [Group X] {a b : X} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have := MulEquiv.orderOf_eq (MulAut.conj c) a
  rw [MulAut.conj_apply, hc] at this
  exact this.symm

section Generic

variable {G : Type} [Group G]

/-- `α` inverts `y`, `y^(2m+1) = 1`: then `y^m α y^{-m} = α y`. -/
theorem conj_alpha_y {α y : G} {m : ℕ} (hinv : α * y * α⁻¹ = y⁻¹)
    (hm : y ^ (2 * m + 1) = 1) : y ^ m * α * (y ^ m)⁻¹ = α * y := by
  have hu : α * y ^ m * α⁻¹ = (y ^ m)⁻¹ := by rw [← conj_pow, hinv, inv_pow]
  have hu' : α * (y ^ m)⁻¹ * α⁻¹ = y ^ m := by
    calc α * (y ^ m)⁻¹ * α⁻¹ = (α * y ^ m * α⁻¹)⁻¹ := by group
      _ = y ^ m := by rw [hu, inv_inv]
  have h2 : y ^ (2 * m) = y⁻¹ := by
    have : y ^ (2 * m) * y = 1 := by rw [← pow_succ]; exact hm
    exact eq_inv_of_mul_eq_one_left this
  calc y ^ m * α * (y ^ m)⁻¹ = y ^ m * (α * (y ^ m)⁻¹ * α⁻¹) * α := by group
    _ = y ^ m * y ^ m * α := by rw [hu']
    _ = y ^ (2 * m) * α := by rw [← pow_add, two_mul]
    _ = y⁻¹ * α := by rw [h2]
    _ = (α * y * α⁻¹) * α := by rw [hinv]
    _ = α * y := by group

theorem class_of_inverted (hE : MonsterExistenceStatement G) :
    ∃ c : Fin 9 → G, (∀ i j, IsConj (c i) (c j) → i = j) ∧
      (∀ i, orderOf (c i) = suborbitClassOrder i) ∧
      ∀ (α y : G) (m : ℕ), orderOf α = 2 → 17 ∣ Nat.card ↥(cent α) → α * y * α⁻¹ = y⁻¹ →
        y ^ (2 * m + 1) = 1 → ∃ i, IsConj y (c i) ∧ TwoPointShape (cent2 α (α * y)) i := by
  obtain ⟨-, a, z, ha2, hz2, haz, hcls, hA, hZ, hgraph⟩ := hE
  obtain ⟨-, c, hinj, -, -, -, hord, hprod, -, hshape, -⟩ := hgraph
  refine ⟨c, hinj, hord, ?_⟩
  intro α y m hα2 h17 hinv hm
  have hαα : α * α = 1 := by
    have := pow_orderOf_eq_one α; rwa [hα2, sq] at this
  have hconj : IsConj a α := by
    rcases hcls α hα2 with h | h
    · exact h
    · exact absurd h17 (hZ α h).2.2.2.2.2
  have hβ : IsConj a (α * y) :=
    hconj.trans (isConj_iff.2 ⟨y ^ m, conj_alpha_y hinv hm⟩)
  obtain ⟨i, hi⟩ := hprod α (α * y) hconj hβ
  have hαy : α * (α * y) = y := by rw [← mul_assoc, hαα, one_mul]
  rw [hαy] at hi
  refine ⟨i, hi, hshape α (α * y) i hconj hβ ?_⟩
  rw [hαy]; exact hi

end Generic

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- transport of the 2A-inversion data along `eG : MGriess ≃* Gmat` -/
theorem transport_inv {α y : Gmat} (hα2 : orderOf α = 2)
    (hcard : Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat)) = 2 * monsterBabyOrder)
    (hinv : α * y * α⁻¹ = y⁻¹) :
    orderOf (eG.symm α) = 2 ∧ 17 ∣ Nat.card ↥(cent (eG.symm α)) ∧
      eG.symm α * eG.symm y * (eG.symm α)⁻¹ = (eG.symm y)⁻¹ := by
  refine ⟨by rw [MulEquiv.orderOf_eq, hα2], ?_, ?_⟩
  · have := card_centralizer_mulEquiv_apply eG.symm α
    change 17 ∣ Nat.card ↥(Subgroup.centralizer ({eG.symm α} : Set MGriess))
    rw [this, hcard]
    norm_num [monsterBabyOrder]
  · have := congrArg eG.symm hinv
    simpa using this

/-- two elements of order 5 of `Gmat` inverted by 2A involutions are conjugate -/
theorem fiveA_conj {y y' : Gmat} (hy : orderOf y = 5) (hy' : orderOf y' = 5)
    (hI : InvertedByTwoA y) (hI' : InvertedByTwoA y') : IsConj y y' := by
  obtain ⟨c, hinj, hord, hc⟩ := class_of_inverted
    (CFSG.Milestones.cl_lit_monster_existence_griess_conway)
  have key : ∀ x : Gmat, orderOf x = 5 → InvertedByTwoA x → IsConj (eG.symm x) (c 7) := by
    intro x hx ⟨α, hα2, hcard, hinv⟩
    obtain ⟨h1, h2, h3⟩ := transport_inv hα2 hcard hinv
    have hx5 : (eG.symm x) ^ (2 * 2 + 1) = 1 := by
      rw [← map_pow, show 2 * 2 + 1 = orderOf x by rw [hx], pow_orderOf_eq_one, map_one]
    obtain ⟨i, hi, -⟩ := hc _ (eG.symm x) 2 h1 h2 h3 hx5
    have ho := orderOf_eq_of_conj' hi
    rw [MulEquiv.orderOf_eq, hx, hord i] at ho
    have : i = 7 := by
      revert ho
      fin_cases i <;> simp [suborbitClassOrder]
    rw [this] at hi
    exact hi
  have h1 := key y hy hI
  have h2 := key y' hy' hI'
  obtain ⟨d, hd⟩ := isConj_iff.1 (h1.trans h2.symm)
  have h3 := congrArg eG hd
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h3
  exact isConj_iff.2 ⟨eG d, h3⟩

/-- **5A uniqueness**: any two `Is5A` elements are conjugate. -/
theorem is5A_conj' {x y : Gmat} (hx : Is5A x) (hy : Is5A y) : IsConj x y :=
  fiveA_conj hx.1 hy.1 hx.2 hy.2

end CFSG.LeanEval.Ore.M.Uniq

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated

/-- **5A uniqueness** (given that `Is5A` is inhabited, so `t5A` is a genuine 5A element) -/
theorem is5A_conj (hex : ∃ t, Is5A t) {x : Gmat} (hx : Is5A x) : IsConj t5A x :=
  Uniq.is5A_conj' (pick_spec hex) hx

end CFSG.LeanEval.Ore.M
