module

public import LeanEval.Ore.Sporadic.B.P7K.Two
public import LeanEval.Ore.Sporadic.B.P7K.Check

/-!
# P7K: the permutation-side theorem (checks discharged)

`p7K_cover_final` / `p7K_two_cover_final`: for any five permutations `s i` of `Fin 80640` whose action
is given by the tables `LtN i` (letters `0..4`, inverses `5..9`), generating a group of order at most
`80640`, every element of `⟨s⟩` is conjugate to one of 27 representatives (12 of them cover the
nontrivial 2-elements).
-/

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.LeanEval.Ore.CertKitBig Equiv

variable {s : Fin 5 → P 80640}

theorem p7K_cover_final (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x)
    (hle : Nat.card (GpS s) ≤ 80640) :
    ∃ r : Fin 27 → P 80640, (∀ c, r c ∈ GpS s) ∧
      (∀ j : Fin 12, app (r ⟨j, by omega⟩) 0 = WPTS.getD j 0) ∧
      (∀ c : Fin 27, orderOf (r c) = ROR.getD c 0) ∧
      (∀ g ∈ GpS s, ∃ c, ∃ y ∈ GpS s, y * g * y⁻¹ = r c) := by
  obtain ⟨r, h1, h2, h3, -, h5, -⟩ := p7K_main chk_all hs hle
  exact ⟨r, h1, h2, h3, h5⟩

theorem p7K_two_cover_final (hs : ∀ i : Fin 5, ∀ x < 80640, app (s i) x = LtN i x)
    (hle : Nat.card (GpS s) ≤ 80640) :
    ∃ r : Fin 12 → P 80640, (∀ j, r j ∈ GpS s) ∧ (∀ j, app (r j) 0 = WPTS.getD j 0) ∧
      (∀ g ∈ GpS s, g ≠ 1 → (∃ k : ℕ, orderOf g = 2 ^ k) →
        ∃ j, ∃ y ∈ GpS s, y * g * y⁻¹ = r j) :=
  p7K_two_cover chk_all hs hle

end CFSG.LeanEval.Ore.P7K
