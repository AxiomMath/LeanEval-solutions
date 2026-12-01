module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Helpers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.Main

set_option maxSynthPendingDepth 3

/-!
# The case `d = 1` of book C-8.9.6 (1) ⇒ (2) (`n = 2`): directly from 8.9.5.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **C-8.9.6, (1) ⇒ (2), case `d = 1` (`n = 2`)**: this is T-8.9.5 with `Σ = B`. -/
theorem exists_isci_of_degEqAt_one (hX : NPVar X k f)
    (hdX : topologicalKrullDim X = (2 : ℕ)) (H : CodimOne X) (hH : IsAmpleDiv (primeDiv H))
    (D₁ D₂ : CodimOne X) (B : Set X) (hB : IsCodimTwo B)
    (h : DegEqAt f 1 H D₁ D₂) :
    ∃ a : X, IsHIsci 1 H a ∧ Disjoint (closure {a}) B ∧
      ¬ closure {a} ⊆ closure {D₁.1} ∧ ¬ closure {a} ⊆ closure {D₂.1} ∧
      IsReducedInter a D₁.1 ∧ IsReducedInter a D₂.1 ∧
      KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) := by
  have hdX' : topologicalKrullDim X = ((1 + 1 : ℕ) : WithBot ℕ∞) := hdX
  obtain ⟨L, hLinv, m, hm, hL⟩ := exists_hasDivClass hX hH
  haveI := hLinv
  let D : Fin 2 → CodimOne X := ![D₁, D₂]
  have hDh : ∀ i, height (D i).1 = 1 := fun i => by
    have := height_eq_of_coheight_eq_one hX 1 hdX' (D i).1 (D i).2
    simpa using this
  have hdeg : ∀ i j, cycleDegree k f L (D i).1 = cycleDegree k f L (D j).1 := by
    intro i j
    rw [← degree_one_eq_cycleDegree L (D i) (hDh i), ← degree_one_eq_cycleDegree L (D j) (hDh j)]
    have h' := h L m hm hL
    fin_cases i <;> fin_cases j <;> simp [D] <;> first | exact h' | exact h'.symm
  have hBfin := finite_of_isCodimTwo_surface hX hdX B hB
  obtain ⟨G, -, hGs, hpr, hred, hiso, hSg, -⟩ := exists_G_of_eq_curve_degree hX hdX
    (fun i => (D i).1) (fun i => hDh i) H hH L m hm hL hdeg B hBfin (∅ : Set X) isClosed_empty
    (fun i hsub => by
      have := hsub (subset_closure rfl)
      exact this)
  have hGh : height G.1 = 1 := by
    have := height_eq_of_coheight_eq_one hX 1 hdX' G.1 G.2
    simpa using this
  refine ⟨G.1, ⟨hGh, fun _ => G, fun _ => hGs, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.iInter_const _).symm
  · exact Set.disjoint_left.mpr fun x hx hxB => hSg x hxB hx
  · intro hsub
    have := eq_of_closure_subset_of_height_eq_one hsub hGh (hDh 0)
    exact hpr 0 (by show closure {(D₁ : X)} ⊆ closure {G.1}; rw [← this])
  · intro hsub
    have := eq_of_closure_subset_of_height_eq_one hsub hGh (hDh 1)
    exact hpr 1 (by show closure {(D₂ : X)} ⊆ closure {G.1}; rw [← this])
  · exact isReducedInter_comm (hred 0)
  · exact isReducedInter_comm (hred 1)
  · rw [Set.inter_comm (closure {G.1}), Set.inter_comm (closure {G.1})]
    exact hiso 0 1

/-- **C-8.9.6, (1) ⇒ (2), case `d ≥ 2` (`n ≥ 3`)**: restrict to a general complete-intersection
surface `S = H_1 ∩ ⋯ ∩ H_{d-1}` (`H_j ∈ |m_j H|` general, normal and irreducible by Bertini
10.1.2, 10.1.15), where `D_i ∩ S` are reduced irreducible curves (10.1.16) with
`(D_i|_S · H|_S) = ∏ m_j (D_i · H^d)` independent of `i`; apply T-8.9.5 on `S` (this is
`exists_isci_of_degEqAt_one`'s argument on `S`) with `Σ = ∅`, `B_S = (B ∩ S) ∪ Sing S` finite, to get
a prime `G_S ⊂ S`, `G_S ∈ |m H|_S|`; lift `G_S = S ∩ D'` with `D'` a general prime member of the
(affine space of) lifts (10.1.15), so that `A := G_S` is an `H`-isci disjoint from `B`. -/
theorem exists_isci_of_degEqAt_ge_two (hX : NPVar X k f) (d : ℕ) (hd : 2 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H : CodimOne X) (hH : IsAmpleDiv (primeDiv H))
    (D₁ D₂ : CodimOne X) (B : Set X) (hB : IsCodimTwo B) (hsing : ∀ x, ¬ IsRegPt x → x ∈ B)
    (h : DegEqAt f d H D₁ D₂) :
    ∃ a : X, IsHIsci d H a ∧ Disjoint (closure {a}) B ∧
      ¬ closure {a} ⊆ closure {D₁.1} ∧ ¬ closure {a} ⊆ closure {D₂.1} ∧
      IsReducedInter a D₁.1 ∧ IsReducedInter a D₂.1 ∧
      KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact exists_isci_of_degEqAt_ge_two_aux hX e (by omega) hdX H hH D₁ D₂ B hB hsing h

end KLOS

end
