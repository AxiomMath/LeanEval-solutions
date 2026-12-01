module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs

set_option maxSynthPendingDepth 3

/-!
# N2 setup: the minimal family

The structure `MinimalFamily` (output of N2.1) and the elementary facts N2.2, N2.3, moved out of
`Minimal.lean` so that the sub-lemmas in `Chow/N2/` can use them.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow

/-- A point `e` whose closure contains a codimension-one point `j` is `j` or the generic point. -/
theorem eq_or_eq_genericPoint_of_mem_closure {X : Scheme.{u}} [IrreducibleSpace X] {j e : X}
    (hj : coheight j = 1) (he : j ∈ closure {e}) : e = j ∨ e = genericPoint X := by
  by_cases hej : e = j
  · exact Or.inl hej
  right
  have hspec : e ⤳ j := specializes_iff_mem_closure.2 he
  have hle : j ≤ e := hspec
  have hlt : j < e := by
    refine lt_of_le_not_ge hle fun h => hej ?_
    exact (hspec.antisymm h).eq
  have h1 : coheight e + 1 ≤ coheight j := Order.coheight_add_one_le hlt
  rw [hj] at h1
  have h0 : coheight e = 0 := by
    have h2 : coheight e ≤ 0 := by
      by_contra hc
      have hc' : 1 ≤ coheight e := by
        have := Order.add_one_le_of_lt (not_le.1 hc)
        simpa using this
      have : (1 : ℕ∞) + 1 ≤ 1 := le_trans (by gcongr) h1
      have h3 : (2 : ℕ∞) ≤ 1 := by simpa [one_add_one_eq_two] using this
      exact absurd h3 (by norm_num)
    exact le_antisymm h2 bot_le
  have hmax : IsMax e := Order.coheight_eq_zero.1 h0
  have hη : e ≤ genericPoint X := genericPoint_specializes e
  have hη' : genericPoint X ≤ e := hmax hη
  exact ((genericPoint_specializes e).antisymm hη').eq.symm


variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}


/-- **The minimal setting** (output of N2.1 for a `Family`): `V = closure {ξ} ⊆ X ×_k Z` is an
irreducible closed set containing the points `v j`, `j ∈ J'`, `J'` infinite, and every closed set not
containing `V` contains only finitely many of them.  Also carries the hypotheses on pairwise
intersections. -/
structure MinimalFamily (f : X ⟶ Spec (.of k)) (d : ℕ) where
  J : Set (CodimOne X)
  fam : Family f d J
  B : Set X
  isCodimTwo : IsCodimTwo B
  pairwise : ∀ y ∈ J, ∀ y' ∈ J, y ≠ y' → closure {y.1} ∩ closure {y'.1} ⊆ B
  J' : Set (CodimOne X)
  subset : J' ⊆ J
  infinite : J'.Infinite
  ξ : fprod f fam.g
  mem : ∀ j ∈ J', fam.v j ∈ closure {ξ}
  finite_of_closed : ∀ A : Set (fprod f fam.g), IsClosed A → ¬ closure {ξ} ⊆ A →
    {j ∈ J' | fam.v j ∈ A}.Finite

namespace MinimalFamily

variable {d : ℕ} (m : MinimalFamily f d)

/-- `V = closure {ξ}`. -/
def V : Set (fprod f m.fam.g) := closure {m.ξ}

/-- `Z₂ = closure {p ξ}`, the closure of the image of `V` in `Z`. -/
def Z₂ : Set m.fam.Z := closure {(pullback.snd f m.fam.g) m.ξ}

/-- **N2.2.** `V ⊆ W`: `W ∩ V` is closed and contains `v j` for infinitely many `j`. -/
theorem V_subset_W : m.V ⊆ m.fam.W := by
  by_contra h
  have hfin := m.finite_of_closed m.fam.W m.fam.isClosed_W h
  refine m.infinite (hfin.subset fun j hj => ⟨hj, m.fam.v_mem j (m.subset hj)⟩)

/-- **N2.3.** `χ|V : V → X` is dominant (`V ⊇ closure {v j}` maps onto the dense set of generic
points of the distinct prime divisors `D_j`; a proper irreducible closed subset of `X` contains at
most one prime divisor). -/
theorem chi_dense (hX : NPVar X k f) [IsProper f] (hdX : topologicalKrullDim X = (d + 1 : ℕ)) :
    closure ((pullback.fst f m.fam.g) '' m.V) = Set.univ := by
  haveI := hX.irreducible
  have hVirr : IsIrreducible m.V := isIrreducible_singleton.closure
  have hirr : IsIrreducible (closure ((pullback.fst f m.fam.g) '' m.V)) :=
    (hVirr.image _ (pullback.fst f m.fam.g).continuous.continuousOn).closure
  obtain ⟨e, he⟩ := QuasiSober.sober hirr isClosed_closure
  have hmem : ∀ j ∈ m.J', j.1 ∈ closure {e} := fun j hj => by
    rw [he.def]
    exact subset_closure ⟨m.fam.v j, m.mem j hj, m.fam.fst_v j (m.subset hj)⟩
  obtain ⟨j, hj, j', hj', hne⟩ := m.infinite.nontrivial
  have hη : e = genericPoint X := by
    rcases eq_or_eq_genericPoint_of_mem_closure j.2 (hmem j hj) with h | h
    · rcases eq_or_eq_genericPoint_of_mem_closure j'.2 (hmem j' hj') with h' | h'
      · exact absurd (Subtype.ext (h.symm.trans h')) hne
      · exact h'
    · exact h
  rw [← he.def, hη]
  exact (genericPoint_spec X).def

end MinimalFamily

end KLOS.Chow

end
