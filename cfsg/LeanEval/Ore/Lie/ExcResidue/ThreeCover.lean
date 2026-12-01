module

public import LeanEval.Ore.Lie.ExcResidue.ThreeData
public import LeanEval.Ore.Lie.ExcResidue.MatCover.SingerCover3_7

/-!
# E7(3): transport of the Singer-type cover from the companion matrix to the word `S₇`
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.LeanEval.Ore.ExcResidue.ThreeData

theorem cover_transport {G : Type*} [Group G] (S S' g : G) (hg : g * S = S' * g)
    (h : ∀ A : G, ∃ P Q : G, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹)) :
    ∀ A : G, ∃ P Q : G, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ A = P * S' * P⁻¹ * (Q * S' ^ ε * Q⁻¹) := by
  intro A
  have hS' : S' = g * S * g⁻¹ := by
    rw [mul_assoc, ← mul_assoc g S, hg]; group
  obtain ⟨P, Q, ε, hε, hA⟩ := h (g⁻¹ * A * g)
  refine ⟨g * P * g⁻¹, g * Q * g⁻¹, ε, hε, ?_⟩
  have hz : S' ^ ε = g * S ^ ε * g⁻¹ := by
    rw [hS']; exact (conj_zpow (a := g) (b := S) (i := ε))
  have e : A = g * (g⁻¹ * A * g) * g⁻¹ := by group
  rw [e, hA, hz, hS']
  group

/-- A word in transvections conjugating the companion matrix to the word `S₇`. -/
@[expose] def gW7 : List (Fin 7 × Fin 7) :=
  [(2, 0), (3, 0), (5, 0), (6, 0), (6, 0), (1, 2), (1, 2), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (6, 1), (2, 3), (2, 3), (1, 2), (3, 2), (3, 2), (4, 2), (4, 2), (5, 2), (6, 2), (3, 4), (3, 4), (1, 3), (4, 3), (4, 3), (0, 4), (0, 4), (1, 4), (1, 4), (3, 4), (5, 4), (5, 4), (6, 4), (6, 4), (5, 6), (0, 5), (1, 5), (2, 5), (6, 5), (6, 5), (1, 6), (2, 6), (2, 6), (3, 6), (3, 6)]

theorem g7_conj : twProd (ZMod 3) 6 gW7 * S7F3 = lw (ZMod 3) 6 lS7 * twProd (ZMod 3) 6 gW7 := by
  apply Subtype.ext
  decide +kernel

theorem cov_E7_F3 : ∀ A : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3),
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * lw (ZMod 3) 6 lS7 * P⁻¹ * (Q * lw (ZMod 3) 6 lS7 ^ ε * Q⁻¹) :=
  cover_transport S7F3 (lw (ZMod 3) 6 lS7) (twProd (ZMod 3) 6 gW7) g7_conj singer_cover7_F3

end CFSG.LeanEval.Ore.ExcResidue
