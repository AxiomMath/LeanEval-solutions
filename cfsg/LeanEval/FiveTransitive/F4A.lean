module

public import CFSG.LieType.Chevalley.EvenRootCommutatorF4
public import CFSG.LieType.Chevalley.ExceptionalLargeEvenCoverTorus
public import LeanEval.FiveTransitive.HRc6

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement

namespace F4C

/-- The commutator factor list of positions `i, j` in the char-2 table. -/
@[expose] def commList (i j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (f4OddCommutatorFactors.lookup (i, j)).getD []

/-- Radical positions (level 1): 8 half-roots (paired `i ↔ 7 - i`), then 6 central long roots. -/
@[expose] def pos1 : Fin 14 → ℕ := ![24, 26, 29, 31, 36, 38, 41, 43, 32, 39, 42, 45, 46, 47]

@[expose] def par1 : Fin 14 → Fin 14 := ![7, 6, 5, 4, 3, 2, 1, 0, 8, 9, 10, 11, 12, 13]

theorem comm1_table : ∀ i j : Fin 14, i ≠ j →
    commList (pos1 i) (pos1 j) = if j = par1 i ∧ i.val < 8 then [(1, 1, 44)] else [] := by
  decide +kernel

theorem comm1_Z : ∀ i : Fin 14, commList (pos1 i) 44 = [] := by decide +kernel
theorem comm1_Z' : ∀ i : Fin 14, commList 44 (pos1 i) = [] := by decide +kernel

variable {F : Type} [Field F]

/-- Root group `x_α` of `F4` in the adjoint group. -/
@[expose] noncomputable def pinF (F : Type) [Field F] (α : Fin Tag.F4.rank → ℤ) :
    Multiplicative F →* adjointGroup Tag.F4 F :=
  (pinnedHom Tag.F4 F α).codRestrict _ fun c => pinnedX_mem_adjointGroup α c.toAdd

theorem coe_pinF (α : Fin Tag.F4.rank → ℤ) (c : Multiplicative F) :
    ((pinF F α c : adjointGroup Tag.F4 F) : ModGL Tag.F4 F) = pinnedX Tag.F4 F α c.toAdd := rfl

theorem pinF_injective (α : Fin Tag.F4.rank → ℤ) : Function.Injective (pinF F α) := by
  intro c d h
  exact pinnedHom_injective Tag.F4 F α (congrArg Subtype.val h)

/-- The root of position `p`. -/
@[expose] def rp (p : ℕ) : Fin Tag.F4.rank → ℤ := orbitCertRoot .F4 p

theorem tabK [CharP F 2] {i j : ℕ} (hi : 24 ≤ i) (hi' : i ≤ 47) (hj : 24 ≤ j) (hj' : j ≤ 47)
    (hij : i ≠ j) (s t : F) :
    ⁅pinF F (rp i) (Multiplicative.ofAdd s), pinF F (rp j) (Multiplicative.ofAdd t)⁆ =
      ((commList i j).map fun f => pinF F (rp f.2.2) (Multiplicative.ofAdd (s ^ f.1 * t ^ f.2.1))).prod := by
  apply (adjointGroup Tag.F4 F).subtype_injective
  rw [map_list_prod, List.map_map]
  have h := (f4_even_positive_root_commutator_table.2.2.2.2) F i j hi hi' hj hj' hij s t
  simp only [commutatorElement_def, map_mul, map_inv, Subgroup.subtype_apply] at h ⊢
  exact h

theorem pos1_bounds : ∀ i, 24 ≤ pos1 i ∧ pos1 i ≤ 47 := by decide
theorem pos1_ne44 : ∀ i, pos1 i ≠ 44 := by decide
theorem par1_inv : ∀ i, par1 (par1 i) = i := by decide
theorem par1_fix : ∀ i : Fin 14, ¬ (i.val < 8) → par1 i = i := by decide
theorem par1_ne : ∀ i : Fin 14, i.val < 8 → par1 i ≠ i := by decide

attribute [local instance] commutatorElement

/-- Generic constructor of the char-`2` radical data from the commutator table. -/
@[expose] noncomputable def mkD (F : Type) [Field F] [CharP F 2] {n : ℕ} (pos : Fin n → ℕ)
    (par : Fin n → Fin n) (zp np : ℕ)
    (hb : ∀ i, 24 ≤ pos i ∧ pos i ≤ 47) (hzb : 24 ≤ zp ∧ zp ≤ 47) (hne : ∀ i, pos i ≠ zp)
    (hinj : ∀ i j, pos i = pos j → i = j)
    (hpar : ∀ i, par (par i) = i)
    (hfix : ∀ i : Fin n, ¬ (i.val < np) → par i = i) (hnf : ∀ i : Fin n, i.val < np → par i ≠ i)
    (htab : ∀ i j : Fin n, i ≠ j →
      commList (pos i) (pos j) = if j = par i ∧ i.val < np then [(1, 1, zp)] else [])
    (htabZ : ∀ i, commList (pos i) zp = []) :
    HRc (adjointGroup Tag.F4 F) F (Fin n) where
  par := par
  hpar := hpar
  x i := pinF F (rp (pos i))
  z := pinF F (rp zp)
  hz := pinF_injective _
  ε i := if i.val < np then 1 else 0
  hC := fun i hi => by
    apply hfix
    intro h
    simp [h] at hi
  hcomm := fun i j a b => by
    by_cases hij : i = j
    · subst hij
      have h1 : ⁅pinF F (rp (pos i)) (Multiplicative.ofAdd a), pinF F (rp (pos i)) (Multiplicative.ofAdd b)⁆ = 1 := by
        rw [commutatorElement_eq_one_iff_commute]
        exact (Commute.all _ _).map (pinF F (rp (pos i)))
      rw [h1]
      by_cases h : par i = i
      · rw [if_pos h.symm]
        have : ¬ (i.val < np) := fun hlt => hnf i hlt h
        simp [this]
      · rw [if_neg (fun h' => h h'.symm)]
    · have h := tabK (F := F) (hb i).1 (hb i).2 (hb j).1 (hb j).2
        (fun h' => hij (hinj i j h')) a b
      rw [h, htab i j hij]
      by_cases hc : j = par i ∧ i.val < np
      · rw [if_pos hc, if_pos hc.1]
        simp [hc.2]
      · rw [if_neg hc]
        have : ¬ j = par i := fun hj => hc ⟨hj, by
          by_contra hlt
          exact hij (by rw [hj, hfix i hlt])⟩
        rw [if_neg this]; rfl
  hzc := fun i a c => by
    have h := tabK (F := F) (hb i).1 (hb i).2 hzb.1 hzb.2
      (hne i) (Multiplicative.toAdd a) (Multiplicative.toAdd c)
    rw [htabZ i] at h
    simp only [ofAdd_toAdd, List.map_nil, List.prod_nil] at h
    exact commutatorElement_eq_one_iff_commute.1 h

theorem pos1_inj : ∀ i j, pos1 i = pos1 j → i = j := by decide
theorem comm1_table' : ∀ i j : Fin 14, i ≠ j →
    commList (pos1 i) (pos1 j) = if j = par1 i ∧ i.val < 8 then [(1, 1, 44)] else [] := comm1_table

/-- The radical `E` of the `B3`-Levi parabolic of `F4`, char `2`. -/
@[expose] noncomputable def f4D1 (F : Type) [Field F] [CharP F 2] :
    HRc (adjointGroup Tag.F4 F) F (Fin 14) :=
  mkD F pos1 par1 44 8 pos1_bounds (by norm_num) pos1_ne44 pos1_inj par1_inv par1_fix par1_ne
    comm1_table' comm1_Z

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
