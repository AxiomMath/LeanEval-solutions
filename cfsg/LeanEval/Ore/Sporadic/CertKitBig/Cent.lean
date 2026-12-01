module

public import LeanEval.Ore.Sporadic.CertKitBig.Sound

/-!
# CertKitBig: centraliser bound `Cset_bound`
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

open Classical in
/-- Elements of `Gp` commuting with `g`, fixing the first `i` base points. -/
noncomputable def Cset (Gp : Subgroup (P n)) (g : P n) (i : ℕ) : Finset (P n) :=
  Finset.univ.filter fun y => y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j

/-- Membership in the centraliser stabiliser chain `Cset Gp g i`: lies in `Gp`, commutes with `g` and fixes the points `< i`. -/
theorem mem_Cset {Gp : Subgroup (P n)} {g : P n} {i : ℕ} {y : P n} :
    y ∈ Cset Gp g i ↔ y ∈ Gp ∧ y * g = g * y ∧ ∀ j < i, app y j = j := by
  unfold Cset
  simp

attribute [irreducible] Cset

/-- One descent step for `Cset` along the transversal data, bounded via the branch lists `A i`. -/
theorem Cset_step {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0)
    {i : ℕ} (hi : i < m) :
    (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := by
  classical
  have hmn := S.hmn
  have himg : (Cset Gp g i).image (fun y => app y i) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    rw [mem_Cset] at hy
    obtain ⟨hyG, hyc, hyfix⟩ := hy
    obtain ⟨τ, hτG, t, hτT, hτpr, hτfix, hτi'⟩ := S.cover i hi 1 Gp.one_mem c.E.idC c.E.idC_pr y hyG
      (by simpa using hyc) (fun j hj => by rw [hyfix j hj, app_one])
    have hτi : app τ i = app y i := by simpa using hτi'
    have hgood := good_of_comm S hyG hyc
    have hdig : ∀ j ≤ i, c.E.dg t j = app y j := by
      intro j hj
      rw [c.E.dg_pr hτpr (by omega)]
      rcases Nat.lt_or_ge j i with hlt | hge
      · rw [hτfix j hlt, hyfix j hlt]
      · obtain rfl : j = i := by omega
        exact hτi
    rw [List.mem_toFinset]
    rcases hA i hi t hτT with h | h | h
    · rw [hdig i le_rfl] at h
      exact h
    · have := condK_of_good S hi (hgood.1 i hi).1 (hgood.1 i hi).2 (x := c.E.idC) (t := t)
        (fun j hj => by
          rw [hdig j hj, c.E.dg_pr c.E.idC_pr (app_lt y (by omega)), app_one])
      rw [this] at h
      exact absurd h (by simp)
    · have h1 := sub_sound S (m - 1 - i) (i + 1) (by omega) τ t hτpr hτG
      rw [h] at h1
      have : y ∈ Yc c.E m c.FXs c.lab Gp g g (i + 1) t := by
        rw [mem_Yc]
        exact ⟨hyG, hyc, fun j hj => hdig j (by omega)⟩
      have h2 := Finset.card_pos.2 ⟨y, this⟩
      omega
  have hfib : ∀ a ∈ (Cset Gp g i).image (fun y => app y i),
      ((Cset Gp g i).filter fun y => app y i = a).card ≤ (Cset Gp g (i + 1)).card := by
    intro a ha
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 ha
    rw [mem_Cset] at hy0
    obtain ⟨hy0G, hy0c, hy0fix⟩ := hy0
    refine Finset.card_le_card_of_injOn (fun y => y0⁻¹ * y) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
      obtain ⟨hy, hya⟩ := hy
      rw [mem_Cset] at hy
      obtain ⟨hyG, hyc, hyfix⟩ := hy
      simp only [Finset.mem_coe]
      rw [mem_Cset]
      refine ⟨Gp.mul_mem (Gp.inv_mem hy0G) hyG, ?_, ?_⟩
      · calc y0⁻¹ * y * g = y0⁻¹ * (y * g) := by rw [mul_assoc]
          _ = y0⁻¹ * (g * y) := by rw [hyc]
          _ = (y0⁻¹ * g) * y := by rw [mul_assoc]
          _ = (g * y0⁻¹) * y := by
              congr 1
              calc y0⁻¹ * g = y0⁻¹ * g * y0 * y0⁻¹ := by group
                _ = y0⁻¹ * (g * y0) * y0⁻¹ := by group
                _ = y0⁻¹ * (y0 * g) * y0⁻¹ := by rw [← hy0c]
                _ = g * y0⁻¹ := by group
          _ = g * (y0⁻¹ * y) := by rw [mul_assoc]
      · intro j hj
        rw [app_mul]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hyfix j hlt]
          have := app_inv_app y0 j
          rwa [hy0fix j hlt] at this
        · obtain rfl : j = i := by omega
          rw [hya]
          exact app_inv_app y0 j
    · intro y1 hy1 y2 hy2 h
      simpa using h
  calc (Cset Gp g i).card ≤ (Cset Gp g (i + 1)).card * ((Cset Gp g i).image (fun y => app y i)).card :=
        Finset.card_le_mul_card_image _ _ hfib
    _ ≤ (Cset Gp g (i + 1)).card * (A i).length := by
        apply Nat.mul_le_mul_left
        calc _ ≤ (A i).toFinset.card := Finset.card_le_card himg
          _ ≤ (A i).length := List.toFinset_card_le _
    _ = _ := mul_comm _ _

/-- At depth `m` the centraliser stabiliser chain has at most one element. -/
theorem Cset_six {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c) :
    (Cset Gp g m).card ≤ 1 := by
  classical
  have : Cset Gp g m ⊆ {1} := by
    intro y hy
    rw [mem_Cset] at hy
    rw [Finset.mem_singleton]
    exact S.base y hy.1 hy.2.2
  exact le_trans (Finset.card_le_card this) (by simp)

/-- Product of the first `d` candidate counts starting at level `i`. -/
@[expose] def Nprod (A : ℕ → List ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (A i).length * Nprod A (i + 1) d

/-- Auxiliary induction bounding `|Cset Gp g i|` by the product of the branch-list lengths. -/
theorem Cset_bound_aux {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0) :
    ∀ d i : ℕ, i + d = m → (Cset Gp g i).card ≤ Nprod A i d := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = m := by omega
    exact Cset_six S
  | succ d ih =>
    intro i hi
    have h1 := Cset_step S A hA (i := i) (by omega)
    have h2 := ih (i + 1) (by omega)
    calc (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := h1
      _ ≤ (A i).length * Nprod A (i + 1) d := Nat.mul_le_mul_left _ h2

/-- The centraliser of `g` in `Gp` has at most `∏ |A i|` elements, given the branch-pruning hypothesis. -/
theorem Cset_bound {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0) :
    (Cset Gp g 0).card ≤ Nprod A 0 m :=
  Cset_bound_aux S A hA m 0 (by omega)

end CFSG.LeanEval.Ore.CertKitBig
