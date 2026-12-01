module

public import LeanEval.Ore.Lie.F4.GaussSupp2
public import LeanEval.Ore.Lie.F4.GaussH2Poly

/-!
# G2 root geometry: degree of the conjugation polynomial at a label pair.

`GoodY j x y`: for all possible lattice weights `u` (row string) and `v` (column string) compatible
with `y_j`-supports, the total exponent is `≤ 4`.  Only three pairs (all `j` = short) are bad.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

@[expose] def vG (a b : ℤ) : Fin Tag.G2.rank → ℤ := fun i => if i.val = 0 then a else b

/-- Possible lattice weights of labels of `G2`. -/
@[expose] def vecSetG2 : Finset (Fin Tag.G2.rank → ℤ) := insert 0 (rootFinset Tag.G2)

@[expose] def GoodY (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Prop :=
  ∀ u ∈ vecSetG2, ∀ v ∈ vecSetG2,
    u = x + (height (τ := Tag.G2) u - height (τ := Tag.G2) x) • (Pi.single j 1 : Fin Tag.G2.rank → ℤ) → height (τ := Tag.G2) x ≤ height (τ := Tag.G2) u →
    y = v + (height (τ := Tag.G2) y - height (τ := Tag.G2) v) • (Pi.single j 1 : Fin Tag.G2.rank → ℤ) → height (τ := Tag.G2) v ≤ height (τ := Tag.G2) y →
    (height (τ := Tag.G2) u - height (τ := Tag.G2) x) + (height (τ := Tag.G2) y - height (τ := Tag.G2) v) ≤ 4

@[expose] def GoodX (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Prop :=
  ∀ u ∈ vecSetG2, ∀ v ∈ vecSetG2,
    x = u + (height (τ := Tag.G2) x - height (τ := Tag.G2) u) • (Pi.single j 1 : Fin Tag.G2.rank → ℤ) → height (τ := Tag.G2) u ≤ height (τ := Tag.G2) x →
    v = y + (height (τ := Tag.G2) v - height (τ := Tag.G2) y) • (Pi.single j 1 : Fin Tag.G2.rank → ℤ) → height (τ := Tag.G2) y ≤ height (τ := Tag.G2) v →
    (height (τ := Tag.G2) x - height (τ := Tag.G2) u) + (height (τ := Tag.G2) v - height (τ := Tag.G2) y) ≤ 4

instance (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Decidable (GoodY j x y) := by unfold GoodY; infer_instance
instance (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Decidable (GoodX j x y) := by unfold GoodX; infer_instance

@[expose] def BadY (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Prop :=
  j.val = 1 ∧ ((x = (vG (1) (0)) ∧ y = (vG (-1) (0))) ∨ (x = (vG (1) (0)) ∧ y = (vG (-1) (-1))) ∨
      (x = (vG (1) (1)) ∧ y = (vG (-1) (0))))

@[expose] def BadX (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Prop :=
  j.val = 1 ∧ ((x = (vG (-1) (0)) ∧ y = (vG (1) (0))) ∨ (x = (vG (-1) (0)) ∧ y = (vG (1) (1))) ∨
      (x = (vG (-1) (-1)) ∧ y = (vG (1) (0))))

instance (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Decidable (BadY j x y) := by
  unfold BadY; infer_instance
instance (j : Fin Tag.G2.rank) (x y : Fin Tag.G2.rank → ℤ) : Decidable (BadX j x y) := by
  unfold BadX; infer_instance

theorem geoY : ∀ j : Fin Tag.G2.rank, ∀ x ∈ vecSetG2, ∀ y ∈ vecSetG2, height (τ := Tag.G2) y < height (τ := Tag.G2) x →
    GoodY j x y ∨ BadY j x y := by
  decide +kernel

theorem geoX : ∀ j : Fin Tag.G2.rank, ∀ x ∈ vecSetG2, ∀ y ∈ vecSetG2, height (τ := Tag.G2) x < height (τ := Tag.G2) y →
    GoodX j x y ∨ BadX j x y := by
  decide +kernel

open CFSG.TauCetiBridge.BigCell Polynomial

theorem lw_mem_vecSetG2 (ρ : Label Tag.G2) : ρ.latticeWeight ∈ vecSetG2 := by
  unfold vecSetG2
  rcases ρ with i | ⟨β, hβ⟩
  · simp [Label.latticeWeight]
  · exact Finset.mem_insert_of_mem (mem_rootFinset.2 hβ)

theorem natDegree_C_mul_X_pow' (c : ℤ) (hc : c ≠ 0) (k : ℕ) :
    (C c * X ^ k : ℤ[X]).natDegree = k := natDegree_C_mul_X_pow k c hc

theorem Ay_deg_bound {j : Fin Tag.G2.rank} {ρ γ : Label Tag.G2}
    (h : GoodY j ρ.latticeWeight γ.latticeWeight) :
    ∀ a b : Fin (nLab Tag.G2), Ay Tag.G2 j (posEquiv Tag.G2 ρ) a ≠ 0 → Ay Tag.G2 j b (posEquiv Tag.G2 γ) ≠ 0 →
      (Ay Tag.G2 j (posEquiv Tag.G2 ρ) a).natDegree + (Ay Tag.G2 j b (posEquiv Tag.G2 γ)).natDegree ≤ 4 := by
  intro a b ha hb
  obtain ⟨α, rfl⟩ := (posEquiv Tag.G2).surjective a
  obtain ⟨β, rfl⟩ := (posEquiv Tag.G2).surjective b
  obtain ⟨c1, e1, s1⟩ := Ay_entry j ρ α
  obtain ⟨c2, e2, s2⟩ := Ay_entry j β γ
  have n1 : c1 ≠ 0 := fun e => ha (by rw [e1, e]; simp)
  have n2 : c2 ≠ 0 := fun e => hb (by rw [e2, e]; simp)
  obtain ⟨w1, l1⟩ := s1 n1
  obtain ⟨w2, l2⟩ := s2 n2
  rw [e1, e2, natDegree_C_mul_X_pow' _ n1, natDegree_C_mul_X_pow' _ n2]
  have hw : ∀ l : Label Tag.G2, l.weight = height l.latticeWeight := Label.weight_eq_height_latticeWeight
  simp only [hw] at w1 w2 l1 l2 ⊢
  have := h α.latticeWeight (lw_mem_vecSetG2 α) β.latticeWeight (lw_mem_vecSetG2 β)
    l1 w1 l2 w2
  omega

theorem Ax_deg_bound {j : Fin Tag.G2.rank} {ρ γ : Label Tag.G2}
    (h : GoodX j ρ.latticeWeight γ.latticeWeight) :
    ∀ a b : Fin (nLab Tag.G2), AxP Tag.G2 j (posEquiv Tag.G2 ρ) a ≠ 0 → AxP Tag.G2 j b (posEquiv Tag.G2 γ) ≠ 0 →
      (AxP Tag.G2 j (posEquiv Tag.G2 ρ) a).natDegree + (AxP Tag.G2 j b (posEquiv Tag.G2 γ)).natDegree ≤ 4 := by
  intro a b ha hb
  obtain ⟨α, rfl⟩ := (posEquiv Tag.G2).surjective a
  obtain ⟨β, rfl⟩ := (posEquiv Tag.G2).surjective b
  obtain ⟨c1, e1, s1⟩ := Ax_entry j ρ α
  obtain ⟨c2, e2, s2⟩ := Ax_entry j β γ
  have n1 : c1 ≠ 0 := fun e => ha (by rw [show AxP Tag.G2 j _ _ = Ax Tag.G2 j _ _ from rfl, e1, e]; simp)
  have n2 : c2 ≠ 0 := fun e => hb (by rw [show AxP Tag.G2 j _ _ = Ax Tag.G2 j _ _ from rfl, e2, e]; simp)
  obtain ⟨w1, l1⟩ := s1 n1
  obtain ⟨w2, l2⟩ := s2 n2
  rw [show AxP Tag.G2 j _ _ = Ax Tag.G2 j _ _ from rfl, show AxP Tag.G2 j _ _ = Ax Tag.G2 j _ _ from rfl,
    e1, e2, natDegree_C_mul_X_pow' _ n1, natDegree_C_mul_X_pow' _ n2]
  have hw : ∀ l : Label Tag.G2, l.weight = height l.latticeWeight := Label.weight_eq_height_latticeWeight
  simp only [hw] at w1 w2 l1 l2 ⊢
  have := h α.latticeWeight (lw_mem_vecSetG2 α) β.latticeWeight (lw_mem_vecSetG2 β)
    l1 w1 l2 w2
  omega

end CFSG.LeanEval.Ore.Chev
