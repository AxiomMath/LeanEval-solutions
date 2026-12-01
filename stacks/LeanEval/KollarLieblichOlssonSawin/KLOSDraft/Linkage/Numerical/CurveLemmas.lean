module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.Formula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.Sections893
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic

set_option maxSynthPendingDepth 3

/-!
# Equal-degree curves (book T-8.9.3, T-8.9.5)

* `exists_sections_curve` (T-8.9.3): a zero scheme of a section of `L^m` on a geometrically
  reduced projective curve whose intersections with the components are reduced finite schemes
  `Spec K ⊔ ... ⊔ Spec K` with `K/k` separable.
* `eq_curve_degree_of_isom_inter`, `exists_G_of_eq_curve_degree` (T-8.9.5, (2)⇒(1) and (1)⇒(2)).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS


/-! ### T-8.9.5 -/

section N895

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **T-8.9.5, (1) ⇒ (2)** (with (3)–(5)). `X` normal projective over `k` (char 0), `H` ample prime,
`c i` (`i` in a finite nonempty index type) irreducible curves (generic points of height 1),
`L` of class `[mH]`. If the degrees `deg_L (C_i) = m (C_i · H)` are all equal, there is a prime
divisor `G ~sa H` (indeed `G ∈ |m' H|`) with the `C_i ∩ G` reduced and mutually `k`-isomorphic,
`G` avoiding the finite set `Σ` and `G ∩ C_i` avoiding any closed `B` containing no `C_i`.
(`dim X = 2` (a surface): for `dim X = 1` the statement is false (elliptic curve `E/ℂ`, `H = P₀`,
`Σ = {P₀}`); for `dim X ≥ 3` the book's multiplicity-one step (G3) needs `C_i ∩ G` in the regular
locus, which fails if `C_i ⊆ Sing X`; the only use is on surfaces.) -/
theorem exists_G_of_eq_curve_degree (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) {ι : Type} [Finite ι] [Nonempty ι]
    (c : ι → X) (hc : ∀ i, height (c i) = 1) (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H))
    (hdeg : ∀ i j, cycleDegree k f L (c i) = cycleDegree k f L (c j))
    (Sg : Set X) (hSg : Sg.Finite) (B : Set X) (hB : IsClosed B)
    (hBc : ∀ i, ¬ closure {c i} ⊆ B) :
    ∃ G : CodimOne X, (∃ m' : ℕ, 1 ≤ m' ∧ LinEquiv X (primeDiv G) (m' • primeDiv H)) ∧
      LinSimilarAmple (primeDiv G) (primeDiv H) ∧
      (∀ i, ¬ closure {c i} ⊆ closure {G.1}) ∧
      (∀ i, IsReducedInter (c i) G.1) ∧
      (∀ i j, KIsoPts f (closure {c i} ∩ closure {G.1}) (closure {c j} ∩ closure {G.1})) ∧
      (∀ s ∈ Sg, s ∉ closure {G.1}) ∧
      (∀ i, closure {c i} ∩ closure {G.1} ∩ B = ∅) :=
  exists_G_surface hX hdim c hc H hH L m hm hL hdeg Sg hSg B hB hBc

/-- **T-8.9.5, (2) ⇒ (1)** (Gap G3 repaired: `G` must be Cartier along `C_i ∩ G`, guaranteed by the
hypothesis that these points are regular points of `X`). -/
theorem eq_curve_degree_of_isom_inter (hX : NPVar X k f) {ι : Type} [Finite ι]
    (c : ι → X) (hc : ∀ i, height (c i) = 1) (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hL : HasDivClass L (m • primeDiv H)) (G : CodimOne X)
    (hG : ∃ m' : ℕ, 1 ≤ m' ∧ LinEquiv X (primeDiv G) (m' • primeDiv H))
    (hpr : ∀ i, ¬ closure {c i} ⊆ closure {G.1})
    (hreg : ∀ i, ∀ x ∈ closure {c i} ∩ closure {G.1}, IsRegPt x)
    (hred : ∀ i, IsReducedInter (c i) G.1)
    (hiso : ∀ i j, KIsoPts f (closure {c i} ∩ closure {G.1}) (closure {c j} ∩ closure {G.1})) :
    ∀ i j, cycleDegree k f L (c i) = cycleDegree k f L (c j) := by
  obtain ⟨m', hm', hG'⟩ := hG
  intro i j
  have hi := cycleDegree_formula hX H L m hm hL G m' hG' (c i) (hc i) (hpr i) (hreg i) (hred i)
  have hj := cycleDegree_formula hX H L m hm hL G m' hG' (c j) (hc j) (hpr j) (hreg j) (hred j)
  rw [ptsDeg_eq_of_kIsoPts (hiso i j)] at hi
  have hm'0 : (m' : ℤ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
  exact mul_left_cancel₀ hm'0 (hi.trans hj.symm)

end N895

end KLOS

end
