module

public import LeanEval.FiveTransitive.KRadData
public import LeanEval.FiveTransitive.E7RadData
public import LeanEval.FiveTransitive.LeviE7RadData

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

namespace E7K

/-- The roots `v` of `E7` with `v k = 0`, in a breadth-first order from the highest root of the
Levi under the simple reflections of the Levi. -/
@[expose] def lev : Fin 60 → Fin Tag.E7.rank → ℤ := ![
  ![0, 1, 1, 2, 2, 2, 1],
  ![0, 1, 1, 2, 2, 1, 1],
  ![0, 1, 1, 2, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 0],
  ![0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 0],
  ![0, 0, 1, 1, 1, 1, 1],
  ![0, 1, 0, 1, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 0, 0],
  ![0, 0, 0, 1, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 0, 0],
  ![0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 1, 1, 1, 0],
  ![0, 0, 1, 1, 1, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, -1],
  ![0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, -1, -1, 0, 0],
  ![0, -1, 0, -1, 0, 0, 0],
  ![0, 0, -1, -1, 0, 0, 0],
  ![0, 0, 0, 0, -1, -1, -1],
  ![0, 0, 0, -1, -1, -1, 0],
  ![0, -1, 0, -1, -1, 0, 0],
  ![0, 0, -1, -1, -1, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0],
  ![0, 0, 0, -1, -1, -1, -1],
  ![0, -1, 0, -1, -1, -1, 0],
  ![0, 0, -1, -1, -1, -1, 0],
  ![0, -1, -1, -1, -1, 0, 0],
  ![0, -1, 0, -1, -1, -1, -1],
  ![0, 0, -1, -1, -1, -1, -1],
  ![0, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -2, -1, 0, 0],
  ![0, -1, -1, -1, -1, -1, -1],
  ![0, -1, -1, -2, -1, -1, 0],
  ![0, -1, -1, -2, -1, -1, -1],
  ![0, -1, -1, -2, -2, -1, 0],
  ![0, -1, -1, -2, -2, -1, -1],
  ![0, -1, -1, -2, -2, -2, -1]]

/-- The node of the simple reflection used to reach `lev a` (`a ≠ 0`). -/
@[expose] def chJ : Fin 60 → Fin 7 := ![0, 5, 4, 6, 3, 6, 1, 2, 6, 5, 2, 6, 6, 5, 3, 6, 5, 5, 4, 4, 6, 5, 4, 4, 5, 6, 5, 4, 3, 3, 6, 5, 4, 3, 2, 1, 5, 4, 3, 1, 2, 4, 3, 1, 2, 2, 3, 1, 2, 2, 1, 2, 2, 3, 2, 3, 3, 4, 4, 5]

/-- The earlier index from which `lev a` is reached (`a ≠ 0`). -/
@[expose] def chB : Fin 60 → Fin 60 := ![0, 0, 1, 1, 2, 2, 4, 4, 4, 5, 6, 6, 7, 8, 10, 10, 11, 12, 13, 14, 14, 15, 16, 17, 19, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 33, 36, 37, 38, 38, 39, 41, 42, 42, 43, 46, 46, 47, 49, 50, 52, 54, 55, 56, 58]

/-- Distance from `rad 0` in the weight graph. -/
@[expose] def dist : Fin 32 → ℕ := ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]

/-- A neighbour of `rad i` one step closer to `rad 0`. -/
@[expose] def par : Fin 32 → Fin 32 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 11, 12, 13, 14, 15, 13, 14, 15, 15, 13, 14, 15, 15, 15, 30]

theorem lev_isRoot : ∀ a, IsRoot Tag.E7 (lev a) := by
  intro a
  rw [isRoot_iff_cert]
  revert a
  decide +kernel

theorem lev_complete : ∀ v, IsRoot Tag.E7 v → v E7Rad.node = 0 → ∃ a, lev a = v := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

theorem rad_complete : ∀ v, IsRoot Tag.E7 v → v E7Rad.node = 1 → ∃ i, E7Rad.rad i = v := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

theorem chain : ∀ a : Fin 60, lev a = LeviE7Rad.rho ∨
    ∃ j : Fin Tag.E7.rank, j ≠ E7Rad.node ∧ ∃ b : Fin 60, b < a ∧
      lev a = reflect Tag.E7 j (lev b) := by
  intro a
  by_cases h : a = 0
  · subst h; left; decide +kernel
  · right
    refine ⟨chJ a, ?_, chB a, ?_, ?_⟩
    · have key : ∀ a : Fin 60, a ≠ 0 → (chJ a).val ≠ E7Rad.node.val := by
        decide +kernel
      exact fun e => key a h (congrArg Fin.val e)
    · revert a; decide +kernel
    · revert a; decide +kernel

theorem sep : ∀ i j : Fin 32, i ≠ j → ∃ a, (∃ i', E7Rad.rad i' = E7Rad.rad i + lev a) ∧
    ¬∃ j', E7Rad.rad j' = E7Rad.rad j + lev a := by
  decide +kernel

theorem step : ∀ i : Fin 32, i ≠ 0 → dist (par i) < dist i ∧
    (∃ a, E7Rad.rad i = E7Rad.rad (par i) + lev a) ∧
    (∃ a, E7Rad.rad (par i) = E7Rad.rad i + lev a) := by
  decide +kernel

theorem dist_zero : ∀ i : Fin 32, dist i = 0 → i = 0 := by
  decide +kernel

theorem conn : ∀ i i' : Fin 32,
    Relation.ReflTransGen (fun i i' => ∃ a, E7Rad.rad i' = E7Rad.rad i + lev a) i i' := by
  have h : ∀ m, ∀ i : Fin 32, dist i = m →
      Relation.ReflTransGen (fun i i' => ∃ a, E7Rad.rad i' = E7Rad.rad i + lev a) 0 i ∧
      Relation.ReflTransGen (fun i i' => ∃ a, E7Rad.rad i' = E7Rad.rad i + lev a) i 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases h0 : i = 0
      · subst h0; exact ⟨.refl, .refl⟩
      · obtain ⟨hd, h1, h2⟩ := step i h0
        obtain ⟨u, v⟩ := ih _ (hi ▸ hd) (par i) rfl
        exact ⟨u.tail h1, Relation.ReflTransGen.head h2 v⟩
  intro i i'
  exact ((h _ i rfl).2).trans (h _ i' rfl).1

end E7K

/-- The `K`-data of `E7`. -/
@[expose] def e7KData : KRadData Tag.E7 where
  D := e7RadData
  D' := leviE7Data
  hk := rfl
  hτ := Or.inl rfl
  N := 60
  lev := E7K.lev
  lev_isRoot := E7K.lev_isRoot
  lev_k := by decide +kernel
  lev_complete := E7K.lev_complete
  rad_complete := E7K.rad_complete
  sep := E7K.sep
  conn := E7K.conn
  chain := E7K.chain
  hn := by decide +kernel
  hn2 := by decide +kernel

end CFSG.Applications.LeanEval.FiveTransitive
