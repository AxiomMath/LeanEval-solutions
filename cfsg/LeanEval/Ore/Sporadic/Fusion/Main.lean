module

public import LeanEval.Ore.Sporadic.Fusion.Count

/-!
# Fusion: the double-counting identity

`card_centralizer_mul_card_conj_inter`: `|C_G(g)| · |g^G ∩ K| = |Fix_{G/K}(g)| · |K|`, by counting
`{x | x⁻¹ g x ∈ K}` in two ways.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- `z` centralises `g` iff `z⁻¹ * g * z = g`. -/
theorem mem_centralizer_singleton_iff' (g z : G) :
    z ∈ Subgroup.centralizer {g} ↔ z⁻¹ * g * z = g := by
  rw [Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    calc z⁻¹ * g * z = z⁻¹ * (g * z) := by group
      _ = g := by rw [h]; group
  · intro h
    calc g * z = z * (z⁻¹ * g * z) := by group
      _ = z * g := by rw [h]

/-- Fibres of `x ↦ x⁻¹ g x` over a class element `k` are cosets of `C_G(g)`. -/
theorem card_fibre_conj (g k : G) (hk : IsConj k g) :
    Nat.card {x : G // x⁻¹ * g * x = k} = Nat.card (Subgroup.centralizer {g}) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hk
  have hy : c⁻¹ * g * c = k := by rw [← hc]; group
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1 * c⁻¹, ?_⟩
      invFun := fun z => ⟨z.1 * c, ?_⟩
      left_inv := fun x => by simp
      right_inv := fun z => by simp }
  · rw [mem_centralizer_singleton_iff']
    have h : x.1⁻¹ * g * x.1 = c⁻¹ * g * c := x.2.trans hy.symm
    calc (x.1 * c⁻¹)⁻¹ * g * (x.1 * c⁻¹) = c * (x.1⁻¹ * g * x.1) * c⁻¹ := by group
      _ = g := by rw [h]; group
  · have := (mem_centralizer_singleton_iff' g z.1).mp z.2
    calc (z.1 * c)⁻¹ * g * (z.1 * c) = c⁻¹ * (z.1⁻¹ * g * z.1) * c := by group
      _ = k := by rw [this, hy]

/-- **Fusion count.** Double counting `{x | x⁻¹ g x ∈ K}` over `G ⧸ K` and over `g^G ∩ K`. -/
theorem card_centralizer_mul_card_conj_inter [Finite G] (g : G) (K : Subgroup G) :
    Nat.card (Subgroup.centralizer {g}) * Nat.card {k : K // IsConj (k : G) g} =
      Nat.card {q : G ⧸ K // g • q = q} * Nat.card K := by
  classical
  have := Fintype.ofFinite G
  let S := {x : G // x⁻¹ * g * x ∈ K}
  -- count over G ⧸ K
  let fA : S → {q : G ⧸ K // g • q = q} := fun x =>
    ⟨(x.1 : G ⧸ K), (smul_quotient_mk_eq_iff g x.1 K).mpr x.2⟩
  have hA : Nat.card S = Nat.card {q : G ⧸ K // g • q = q} * Nat.card K := by
    refine card_eq_mul_of_fibres fA _ fun q => ?_
    rw [← card_fibre_quotient K q.1]
    refine Nat.card_congr
      { toFun := fun s => ⟨s.1.1, congrArg Subtype.val s.2⟩
        invFun := fun x => ⟨⟨x.1, (smul_quotient_mk_eq_iff g x.1 K).mp (by
          rw [x.2]; exact q.2)⟩, Subtype.ext x.2⟩
        left_inv := fun s => rfl
        right_inv := fun x => rfl }
  -- count over g^G ∩ K
  let fB : S → {k : K // IsConj (k : G) g} := fun x =>
    ⟨⟨x.1⁻¹ * g * x.1, x.2⟩, isConj_iff.mpr ⟨x.1, by group⟩⟩
  have hB : Nat.card S = Nat.card (Subgroup.centralizer {g}) * Nat.card {k : K // IsConj (k : G) g} := by
    rw [mul_comm]
    refine card_eq_mul_of_fibres fB _ fun k => ?_
    rw [← card_fibre_conj g k.1.1 k.2]
    refine Nat.card_congr
      { toFun := fun s => ⟨s.1.1, congrArg (fun k : {k : K // IsConj (k : G) g} => (k.1 : G)) s.2⟩
        invFun := fun x => ⟨⟨x.1, by rw [x.2]; exact k.1.2⟩, Subtype.ext (Subtype.ext x.2)⟩
        left_inv := fun s => rfl
        right_inv := fun x => rfl }
  rw [← hB, ← hA]

end CFSG.LeanEval.Ore
