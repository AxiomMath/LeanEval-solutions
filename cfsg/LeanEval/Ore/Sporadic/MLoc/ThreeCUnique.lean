module

public import LeanEval.Ore.Sporadic.MLoc.FiveAUnique
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCorrSporadicDihedralGW
public import CFSG.Sporadic.Fi23.Simple

/-!
# Uniqueness of the class 3C

Two elements `x, y` of order 3 inverted by 2A involutions `α` with `C(α) ∩ C(x) ≅ Th` are conjugate:
`x = α · αx` is a product of two 2A involutions, so lies in the suborbit class `c 3` (shape
`Fi23`) or `c 4` (shape `Th`); `|Th| ≠ |Fi23|` excludes `c 3`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.Uniq

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.Blueprint

/-- the order of the two-point centraliser is preserved by `eG` -/
theorem card_inf_cent_eG (α x : Gmat) :
    Nat.card ↥(cent (eG.symm α) ⊓ cent (eG.symm x)) =
      Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({x} : Set Gmat)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv eG.toEquiv ?_)
  intro g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := congrArg eG h1; simpa using this
    · have := congrArg eG h2; simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := congrArg eG.symm h1; simpa using this
    · have := congrArg eG.symm h2; simpa using this

theorem cent2_eq {G : Type} [Group G] (α y : G) : cent2 α (α * y) = cent α ⊓ cent y := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, mul_left_cancel (a := α) ?_⟩
    calc α * (y * g) = (α * y) * g := by group
      _ = g * (α * y) := h2
      _ = (g * α) * y := by group
      _ = (α * g) * y := by rw [← h1]
      _ = α * (g * y) := by group
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    calc (α * y) * g = α * (y * g) := by group
      _ = α * (g * y) := by rw [h2]
      _ = (α * g) * y := by group
      _ = (g * α) * y := by rw [h1]
      _ = g * (α * y) := by group

/-- **3C uniqueness** -/
theorem threeC_conj {x y : Gmat} (hx : Is3C x) (hy : Is3C y) : IsConj x y := by
  obtain ⟨c, hinj, hord, hc⟩ := class_of_inverted
    (CFSG.Milestones.cl_lit_monster_existence_griess_conway)
  have key : ∀ x : Gmat, Is3C x → IsConj (eG.symm x) (c 4) := by
    intro x ⟨hx3, α, hα2, hcard, hinv, ⟨eTh⟩⟩
    obtain ⟨h1, h2, h3⟩ := transport_inv hα2 hcard hinv
    have hx5 : (eG.symm x) ^ (2 * 1 + 1) = 1 := by
      rw [← map_pow, show 2 * 1 + 1 = orderOf x by rw [hx3], pow_orderOf_eq_one, map_one]
    obtain ⟨i, hi, hsh⟩ := hc _ (eG.symm x) 1 h1 h2 h3 hx5
    have ho := orderOf_eq_of_conj' hi
    rw [MulEquiv.orderOf_eq, hx3, hord i] at ho
    have hi34 : i = 3 ∨ i = 4 := by
      revert ho
      fin_cases i <;> simp [suborbitClassOrder]
    rcases hi34 with rfl | rfl
    · exfalso
      obtain ⟨eF⟩ : Nonempty (↥(cent2 (eG.symm α) (eG.symm α * eG.symm x)) ≃*
          NativeSporadic.Fi23) := hsh
      have hc1 := Nat.card_congr eF.toEquiv
      rw [cent2_eq, card_inf_cent_eG, Nat.card_congr eTh.toEquiv,
        CFSG.ComponentClassification.UnbalancedCorr.card_nativeTh,
        CFSG.Sporadic.Fi23.card_Fi23] at hc1
      norm_num at hc1
    · exact hi
  have h1 := key x hx
  have h2 := key y hy
  obtain ⟨d, hd⟩ := isConj_iff.1 (h1.trans h2.symm)
  have h3 := congrArg eG hd
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h3
  exact isConj_iff.2 ⟨eG d, h3⟩

end CFSG.LeanEval.Ore.M.Uniq

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated

/-- **3C uniqueness** (given that `Is3C` is inhabited, so `t3C` is a genuine 3C element) -/
theorem is3C_conj (hex : ∃ t, Is3C t) {x : Gmat} (hx : Is3C x) : IsConj t3C x :=
  Uniq.threeC_conj (pick_spec hex) hx

end CFSG.LeanEval.Ore.M
