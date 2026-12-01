module

public import LeanEval.Ore.Lie.TwistedE6.G.Core
public import LeanEval.Ore.Lie.TwistedE6.G.SL2Aux

/-!
# ²E₆ `GaussCore` fields: statements (item I1)

Every field of `GaussAbstract.GaussCore` for the twisted data of `Core.lean`, as a separate lemma.
Proved: the SL₂-level fields. Proved in FieldsA*.lean (namespace `A`; they import this file): xx_mem_pos, yy_mem_neg, rad_le_pos, negrad_le_neg, conj_rad, conj_negrad, xx_mem_rad. Proved in FieldsB2-B4.lean (namespace `B`): tor_comm, tor_conj, hge_decomp. pos_decomp, neg_decomp: FieldsB5/B6 (namespace `B`). No sorry remains here.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

-- additivity / homomorphism properties (follow from `rho` being a hom and the `SL₂` identities)
theorem xx_add (j) (a b : Apar θ j) : xx hθ j (a + b) = xx hθ j a * xx hθ j b := by
  unfold xx; rw [uSL_add, map_mul]
theorem yy_add (j) (a b : Apar θ j) : yy hθ j (a + b) = yy hθ j a * yy hθ j b := by
  unfold yy; rw [vSL_add, map_mul]
theorem xx_zero (j) : xx hθ j (0 : Apar θ j) = 1 := by
  unfold xx; rw [uSL_zero, map_one]
theorem yy_zero (j) : yy hθ j (0 : Apar θ j) = 1 := by
  unfold yy; rw [vSL_zero, map_one]
theorem tt_mul (j) (a b : (Apar θ j)ˣ) : tt hθ j (a * b) = tt hθ j a * tt hθ j b := by
  unfold tt; rw [HSL_mul, map_mul]
theorem tt_one (j) : tt hθ j (1 : (Apar θ j)ˣ) = 1 := by
  unfold tt; rw [HSL_one, map_one]

-- membership (xx_mem_pos, yy_mem_neg, rad_le_pos, negrad_le_neg, xx_mem_rad, conj_rad, conj_negrad: FieldsA*.lean, namespace `A`)
theorem xx_mem_levi (j) (a : Apar θ j) : xx hθ j a ∈ Levi hθ j :=
  Subgroup.mem_sup_left ⟨uSL a, rfl⟩
theorem yy_mem_levi (j) (a : Apar θ j) : yy hθ j a ∈ Levi hθ j :=
  Subgroup.mem_sup_left ⟨vSL a, rfl⟩
theorem tt_mem_tor (j) (t : (Apar θ j)ˣ) : tt hθ j t ∈ Tor hθ :=
  (le_iSup (fun j => Subgroup.closure (Set.range (tt hθ j))) j) (Subgroup.subset_closure ⟨t, rfl⟩)
theorem tt_mem_hge (j) (t : (Apar θ j)ˣ) : tt hθ j t ∈ Hge hθ j.val :=
  (le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .F4)) (_ : j.val ≤ l.val) =>
    Subgroup.closure (Set.range (tt hθ l))) j le_rfl le_rfl) (Subgroup.subset_closure ⟨t, rfl⟩)
theorem tor_le_levi (j) : Tor hθ ≤ Levi hθ j := le_sup_right

-- rank-one identity
theorem rank_one (j) (b c : Apar θ j) (h : 1 + b * c ≠ 0) :
    xx hθ j b * yy hθ j c =
      yy hθ j (c / (1 + b * c)) * tt hθ j (Units.mk0 _ h) * xx hθ j (b / (1 + b * c)) := by
  unfold xx yy tt
  rw [← map_mul, ← map_mul, ← map_mul, sl2_xy b c h]

-- radicals

-- torus (tor_comm, tor_conj, hge_decomp: FieldsB2-B4.lean, namespace `B`)
theorem hge_le_tor (m : ℕ) : Hge hθ m ≤ Tor hθ :=
  iSup₂_le fun l _ => le_iSup (fun j => Subgroup.closure (Set.range (tt hθ j))) l
theorem hge_anti {m m' : ℕ} (h : m ≤ m') : Hge hθ m' ≤ Hge hθ m :=
  iSup₂_le fun l hl => le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .F4)) (_ : m ≤ l.val) =>
    Subgroup.closure (Set.range (tt hθ l))) l (h.trans hl) le_rfl
theorem hge_top : Hge hθ (Tag.rank .F4) = ⊥ := by
  rw [eq_bot_iff]
  exact iSup₂_le fun l hl => absurd l.2 (by omega)

end CFSG.LeanEval.Ore.TwistedE6Core
