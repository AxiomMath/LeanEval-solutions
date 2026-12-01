module

public import LeanEval.FiveTransitive.KRadData
public import LeanEval.FiveTransitive.E8RadData
public import LeanEval.FiveTransitive.LeviE8RadData

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

namespace E8K

/-- The roots `v` of `E8` with `v k = 0`, in a breadth-first order from the highest root of the
Levi under the simple reflections of the Levi. -/
@[expose] def lev : Fin 126 → Fin Tag.E8.rank → ℤ := ![
  ![2, 2, 3, 4, 3, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0],
  ![1, 2, 2, 4, 3, 2, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 2, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![1, 1, 2, 2, 2, 2, 1, 0],
  ![1, 1, 2, 3, 2, 1, 1, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![1, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 2, 2, 1, 1, 0],
  ![1, 1, 2, 3, 2, 1, 0, 0],
  ![0, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0],
  ![0, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 1, 1, 0, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![0, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![0, 1, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 2, 1, 0, 0, 0],
  ![0, 0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1, 0, 0],
  ![0, 1, 1, 2, 1, 0, 0, 0],
  ![1, 0, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0, 0],
  ![0, 0, 0, 1, 1, 1, 1, 0],
  ![0, 0, 1, 1, 1, 1, 0, 0],
  ![0, 1, 0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 0, 0, 0],
  ![1, 0, 1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 0, 1, 1, 1, 0, 0, 0],
  ![0, 1, 0, 1, 1, 0, 0, 0],
  ![0, 1, 1, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 0, 0],
  ![0, 0, 0, 1, 1, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0],
  ![0, 0, 0, 0, -1, 0, 0, 0],
  ![0, 0, 0, -1, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, -1, 0],
  ![0, 0, 0, 0, -1, -1, 0, 0],
  ![0, 0, 0, -1, -1, 0, 0, 0],
  ![0, -1, 0, -1, 0, 0, 0, 0],
  ![0, 0, -1, -1, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, -1, -1, -1, 0],
  ![0, 0, 0, -1, -1, -1, 0, 0],
  ![0, -1, 0, -1, -1, 0, 0, 0],
  ![0, 0, -1, -1, -1, 0, 0, 0],
  ![0, -1, -1, -1, 0, 0, 0, 0],
  ![-1, 0, -1, -1, 0, 0, 0, 0],
  ![0, 0, 0, -1, -1, -1, -1, 0],
  ![0, -1, 0, -1, -1, -1, 0, 0],
  ![0, 0, -1, -1, -1, -1, 0, 0],
  ![0, -1, -1, -1, -1, 0, 0, 0],
  ![-1, 0, -1, -1, -1, 0, 0, 0],
  ![-1, -1, -1, -1, 0, 0, 0, 0],
  ![0, -1, 0, -1, -1, -1, -1, 0],
  ![0, 0, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -1, -1, -1, 0, 0],
  ![-1, 0, -1, -1, -1, -1, 0, 0],
  ![-1, -1, -1, -1, -1, 0, 0, 0],
  ![0, -1, -1, -2, -1, 0, 0, 0],
  ![0, -1, -1, -1, -1, -1, -1, 0],
  ![-1, 0, -1, -1, -1, -1, -1, 0],
  ![-1, -1, -1, -1, -1, -1, 0, 0],
  ![0, -1, -1, -2, -1, -1, 0, 0],
  ![-1, -1, -1, -2, -1, 0, 0, 0],
  ![-1, -1, -1, -1, -1, -1, -1, 0],
  ![0, -1, -1, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -2, -1, -1, 0, 0],
  ![0, -1, -1, -2, -2, -1, 0, 0],
  ![-1, -1, -2, -2, -1, 0, 0, 0],
  ![-1, -1, -1, -2, -1, -1, -1, 0],
  ![0, -1, -1, -2, -2, -1, -1, 0],
  ![-1, -1, -2, -2, -1, -1, 0, 0],
  ![-1, -1, -1, -2, -2, -1, 0, 0],
  ![-1, -1, -2, -2, -1, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -1, -1, 0],
  ![0, -1, -1, -2, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -2, -1, 0, 0],
  ![-1, -1, -2, -2, -2, -1, -1, 0],
  ![-1, -1, -1, -2, -2, -2, -1, 0],
  ![-1, -1, -2, -3, -2, -1, 0, 0],
  ![-1, -1, -2, -3, -2, -1, -1, 0],
  ![-1, -1, -2, -2, -2, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -1, 0, 0],
  ![-1, -2, -2, -3, -2, -1, -1, 0],
  ![-1, -1, -2, -3, -2, -2, -1, 0],
  ![-1, -2, -2, -3, -2, -2, -1, 0],
  ![-1, -1, -2, -3, -3, -2, -1, 0],
  ![-1, -2, -2, -3, -3, -2, -1, 0],
  ![-1, -2, -2, -4, -3, -2, -1, 0],
  ![-1, -2, -3, -4, -3, -2, -1, 0],
  ![-2, -2, -3, -4, -3, -2, -1, 0]]

/-- The node of the simple reflection used to reach `lev a` (`a ≠ 0`). -/
@[expose] def chJ : Fin 126 → Fin 8 := ![0, 0, 2, 3, 1, 4, 4, 5, 3, 5, 6, 2, 5, 6, 0, 5, 4, 6, 5, 4, 6, 6, 4, 6, 3, 6, 5, 3, 6, 1, 6, 5, 1, 2, 6, 5, 6, 5, 2, 6, 6, 5, 5, 4, 3, 6, 5, 5, 4, 4, 4, 6, 5, 4, 4, 3, 5, 6, 5, 4, 3, 3, 2, 6, 5, 4, 3, 2, 1, 0, 5, 4, 3, 1, 2, 0, 4, 3, 1, 2, 2, 0, 3, 1, 2, 2, 0, 0, 1, 2, 2, 0, 0, 3, 2, 0, 0, 3, 3, 0, 3, 3, 4, 2, 3, 4, 2, 4, 2, 4, 5, 4, 4, 5, 3, 3, 5, 1, 1, 5, 5, 4, 4, 3, 2, 0]

/-- The earlier index from which `lev a` is reached (`a ≠ 0`). -/
@[expose] def chB : Fin 126 → Fin 126 := ![0, 0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 8, 9, 11, 11, 12, 12, 14, 15, 15, 16, 18, 18, 19, 19, 21, 22, 22, 24, 24, 25, 27, 27, 27, 28, 29, 30, 32, 32, 33, 34, 36, 37, 38, 38, 39, 40, 41, 42, 44, 44, 45, 46, 47, 49, 50, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 66, 67, 70, 71, 72, 72, 73, 74, 76, 77, 77, 78, 79, 80, 82, 82, 83, 84, 85, 85, 88, 89, 90, 90, 92, 94, 94, 96, 97, 98, 99, 100, 101, 101, 104, 104, 105, 106, 108, 109, 111, 112, 112, 114, 115, 115, 118, 119, 120, 122, 123, 124]

/-- Distance from `rad 0` in the weight graph. -/
@[expose] def dist : Fin 56 → ℕ := ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]

/-- A neighbour of `rad i` one step closer to `rad 0`. -/
@[expose] def par : Fin 56 → Fin 56 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 16, 0, 0, 0, 20, 0, 0, 23, 0, 25, 25, 0, 0, 29, 0, 31, 31, 0, 34, 34, 34, 0, 38, 38, 38, 38, 38, 0, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 54]

theorem lev_isRoot : ∀ a, IsRoot Tag.E8 (lev a) := by
  intro a
  rw [isRoot_iff_cert]
  revert a
  decide +kernel

theorem lev_complete : ∀ v, IsRoot Tag.E8 v → v E8Rad.node = 0 → ∃ a, lev a = v := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

theorem rad_complete : ∀ v, IsRoot Tag.E8 v → v E8Rad.node = 1 → ∃ i, E8Rad.rad i = v := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

theorem chain : ∀ a : Fin 126, lev a = LeviE8Rad.rho ∨
    ∃ j : Fin Tag.E8.rank, j ≠ E8Rad.node ∧ ∃ b : Fin 126, b < a ∧
      lev a = reflect Tag.E8 j (lev b) := by
  intro a
  by_cases h : a = 0
  · subst h; left; decide +kernel
  · right
    refine ⟨chJ a, ?_, chB a, ?_, ?_⟩
    · have key : ∀ a : Fin 126, a ≠ 0 → (chJ a).val ≠ E8Rad.node.val := by
        decide +kernel
      exact fun e => key a h (congrArg Fin.val e)
    · revert a; decide +kernel
    · revert a; decide +kernel

theorem sep : ∀ i j : Fin 56, i ≠ j → ∃ a, (∃ i', E8Rad.rad i' = E8Rad.rad i + lev a) ∧
    ¬∃ j', E8Rad.rad j' = E8Rad.rad j + lev a := by
  decide +kernel

theorem step : ∀ i : Fin 56, i ≠ 0 → dist (par i) < dist i ∧
    (∃ a, E8Rad.rad i = E8Rad.rad (par i) + lev a) ∧
    (∃ a, E8Rad.rad (par i) = E8Rad.rad i + lev a) := by
  decide +kernel

theorem dist_zero : ∀ i : Fin 56, dist i = 0 → i = 0 := by
  decide +kernel

theorem conn : ∀ i i' : Fin 56,
    Relation.ReflTransGen (fun i i' => ∃ a, E8Rad.rad i' = E8Rad.rad i + lev a) i i' := by
  have h : ∀ m, ∀ i : Fin 56, dist i = m →
      Relation.ReflTransGen (fun i i' => ∃ a, E8Rad.rad i' = E8Rad.rad i + lev a) 0 i ∧
      Relation.ReflTransGen (fun i i' => ∃ a, E8Rad.rad i' = E8Rad.rad i + lev a) i 0 := by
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

end E8K

/-- The `K`-data of `E8`. -/
@[expose] def e8KData : KRadData Tag.E8 where
  D := e8RadData
  D' := leviE8Data
  hk := rfl
  hτ := Or.inr rfl
  N := 126
  lev := E8K.lev
  lev_isRoot := E8K.lev_isRoot
  lev_k := by decide +kernel
  lev_complete := E8K.lev_complete
  rad_complete := E8K.rad_complete
  sep := E8K.sep
  conn := E8K.conn
  chain := E8K.chain
  hn := by decide +kernel
  hn2 := by decide +kernel

end CFSG.Applications.LeanEval.FiveTransitive
