module

public import LeanEval.Ore.Lie.TrialityD4.Core
public import LeanEval.Ore.Lie.TrialityD4.SL2Aux

/-!
# ³D₄ `GaussCore` fields: statements (item I1)

Every field of `GaussAbstract.GaussCore` for the twisted data of `Core.lean`, as a separate lemma.
The lemmas that were originally sorried here now live in `FieldsA.lean` (radical/membership) and `FieldsB.lean` (torus/decomposition).
proved lemma into a file of its own and re-export).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.TitsSimplicity
  CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

-- additivity / homomorphism properties (follow from `rho` being a hom and the `SL₂` identities)
theorem xx_add (j) (a b : Apar σ j) : xx hσ j (a + b) = xx hσ j a * xx hσ j b := by
  unfold xx; rw [uSL_add, map_mul]
theorem yy_add (j) (a b : Apar σ j) : yy hσ j (a + b) = yy hσ j a * yy hσ j b := by
  unfold yy; rw [vSL_add, map_mul]
theorem xx_zero (j) : xx hσ j (0 : Apar σ j) = 1 := by
  unfold xx; rw [uSL_zero, map_one]
theorem yy_zero (j) : yy hσ j (0 : Apar σ j) = 1 := by
  unfold yy; rw [vSL_zero, map_one]
theorem tt_mul (j) (a b : (Apar σ j)ˣ) : tt hσ j (a * b) = tt hσ j a * tt hσ j b := by
  unfold tt; rw [HSL_mul, map_mul]
theorem tt_one (j) : tt hσ j (1 : (Apar σ j)ˣ) = 1 := by
  unfold tt; rw [HSL_one, map_one]

-- membership
theorem xx_mem_levi (j) (a : Apar σ j) : xx hσ j a ∈ Levi hσ j :=
  Subgroup.mem_sup_left ⟨uSL a, rfl⟩
theorem yy_mem_levi (j) (a : Apar σ j) : yy hσ j a ∈ Levi hσ j :=
  Subgroup.mem_sup_left ⟨vSL a, rfl⟩
theorem tt_mem_tor (j) (t : (Apar σ j)ˣ) : tt hσ j t ∈ Tor hσ :=
  (le_iSup (fun j => Subgroup.closure (Set.range (tt hσ j))) j) (Subgroup.subset_closure ⟨t, rfl⟩)
theorem tt_mem_hge (j) (t : (Apar σ j)ˣ) : tt hσ j t ∈ Hge hσ j.val :=
  (le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .G2)) (_ : j.val ≤ l.val) =>
    Subgroup.closure (Set.range (tt hσ l))) j le_rfl le_rfl) (Subgroup.subset_closure ⟨t, rfl⟩)
theorem tor_le_levi (j) : Tor hσ ≤ Levi hσ j := le_sup_right

-- rank-one identity
theorem rank_one (j) (b c : Apar σ j) (h : 1 + b * c ≠ 0) :
    xx hσ j b * yy hσ j c =
      yy hσ j (c / (1 + b * c)) * tt hσ j (Units.mk0 _ h) * xx hσ j (b / (1 + b * c)) := by
  unfold xx yy tt
  rw [← map_mul, ← map_mul, ← map_mul, sl2_xy b c h]

-- radicals

-- torus
theorem hge_le_tor (m : ℕ) : Hge hσ m ≤ Tor hσ :=
  iSup₂_le fun l _ => le_iSup (fun j => Subgroup.closure (Set.range (tt hσ j))) l
theorem hge_anti {m m' : ℕ} (h : m ≤ m') : Hge hσ m' ≤ Hge hσ m :=
  iSup₂_le fun l hl => le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .G2)) (_ : m ≤ l.val) =>
    Subgroup.closure (Set.range (tt hσ l))) l (h.trans hl) le_rfl
theorem hge_top : Hge hσ (Tag.rank .G2) = ⊥ := by
  rw [eq_bot_iff]
  exact iSup₂_le fun l hl => absurd l.2 (by omega)

end CFSG.LeanEval.Ore.TrialityD4Core
