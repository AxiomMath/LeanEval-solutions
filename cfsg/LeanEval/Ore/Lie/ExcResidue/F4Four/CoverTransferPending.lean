module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.Final
public import LeanEval.Ore.Lie.ExcResidue.F4Four.CoverTransfer

/-!
# F4(4): transfer of `cover_F4four_GF4` along `e : GF4 ≃+* K` (from `cover_F4four_K`, fac0e429)

`coverStmt_of_GF4`: the cover over `GF4` (`cover_F4four_GF4`, fac0e429) gives `CoverStmt e (e wG)` for every
four-element field `K` with a ring equivalence `e`.  The proof maps the identity along the induced hom
`Amb GF4 →* Amb K` (`elt`, `theta`, inverse commute with entrywise `e`); sources go to `srcElt e i`.
To be proved by fac0e429 (`cover_F4four_K`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem coverStmt_of_GF4 (e : GF4 ≃+* K) :
    CoverStmt e (Units.map (e : GF4 →+* K).toMonoidHom wG) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    exact GF4.card_eq
  intro A a ha
  obtain ⟨s, hs, opt, P, Q, h⟩ := cover_F4four_K hK e A a ha
  obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
  simp only [srcGF4, List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl
  · exact ⟨0, opt, P, Q, h⟩
  · exact ⟨1, opt, P, Q, h⟩
  · exact ⟨2, opt, P, Q, h⟩

end CFSG.LeanEval.Ore.ExcResidue.F4Four
