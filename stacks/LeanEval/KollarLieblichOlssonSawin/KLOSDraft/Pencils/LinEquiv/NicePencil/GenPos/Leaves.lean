module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.DimFormula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.BaseLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.PairBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Exists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.PairDisjoint

set_option maxSynthPendingDepth 3

/-!
# Sorried leaves for `open_genpos` (Bertini for the prime divisor `Y = closure {y}`)

Fix `X` normal projective of dimension `d + 1 ≥ 2`, `A` basis-ample, `x₀` a closed regular point
and `y ∈ CodimOne X` with `x₀ ∉ closure {y}` (the hypothesis `hxA` of `open_genpos`: without it
the statement is false for `d = 1`).  `V = V_m(x₀) ⊂ L k (m A)`.

* `nonVert_isZariskiOpen` (PROVED): `NonVertAt` is a Zariski-open condition on `(s,t) ∈ V × V`.
  Via `nonVert_residue` (residue-field model, `Residue.lean`) and
  `isZariskiOpen_transcendental_ratio` (`Alg.lean`: the complement is cut out by the maximal
  minors of the vectors `(t̄, ω_1 s̄, …, ω_n s̄)` for a `k`-basis `ω_i` of the finite algebraic
  closure of `k` in `κ(Y)`).
* `nonVert_exists`: for `m ≫ 0`, `V|_Y` is base point free (as `x₀ ∉ Y`) and gives a finite
  morphism of `Y` to its image, of dimension `dim Y = d ≥ 1`; some ratio of two sections is
  non-constant, hence transcendental over `k`.  EXTERNAL (ampleness).
* `codimTwo_open` (Bertini 10.1.16(1) for `Z = Y`, `W = {x₀}`, then the same for `t`, or
  directly `Y ∩ Z(s) ∩ Z(t)` of dimension `dim Y - 2`; for `d = 1` this says `Y ∩ B = ∅`).
  The base locus has codimension `≥ 2` in `Y`, in the form `coheight_Y(b) ≥ 2` for `b ∈ Y ∩ B`.
  EXTERNAL (Bertini cluster + dimension theory of varieties).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- `NonVertAt` is Zariski-open on `V × V` for any finite-dimensional space `V ⊆ L(E)`. -/
theorem nonVert_isZariskiOpen [IsProper f] (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (V : Submodule k X.functionField), (∀ g ∈ V, g ∈ L k E) → FiniteDimensional k V →
      ∀ y : CodimOne X, IsZariskiOpen (k := k) {p : V × V | NonVertAt (k := k) E y p.1 p.2} := by
  letI := functionFieldAlgebra f
  intro V hV hfd y
  obtain ⟨κ, _, _, hfin, ev, hev⟩ := nonVert_residue hX E y
  let ev' : V →ₗ[k] κ := ev ∘ₗ (V.subtype.codRestrict (L k E) (fun g => hV g g.2))
  have := isZariskiOpen_transcendental_ratio (k := k) ev'
  convert this using 1
  ext p
  exact hev ⟨p.1, hV _ p.1.2⟩ ⟨p.2, hV _ p.2.2⟩

/-- **Bertini for `Y`** (dimension count): for general `(s,t)` the base locus meets
`Y = closure {y}` in dimension `≤ dim Y - 2`.  For `d ≥ 2` this follows from the tuple Bertini
theorem for `X` (`pair_base_general`: `B = Z(s) ∩ Z(t)` is irreducible of dimension `d - 1` and
contains `x₀ ∉ Y`, so `B ∩ Y` is a proper closed subset); for `d = 1` the base locus misses `Y`
for a general pair (`pair_disjoint_general`: the incidence variety is proper over the parameter
space and a good pair exists). -/
theorem codimTwo_bertini [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (y : CodimOne X) (hy : x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V →
        ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
          ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
            ∀ b (_ : b ∈ closure ({y.1} : Set X)),
              b ∈ HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
                topologicalKrullDim (closure ({b} : Set X)) + 2 ≤
                  topologicalKrullDim (closure ({y.1} : Set X)) := by
  letI := functionFieldAlgebra f
  by_cases hd2 : 2 ≤ d
  · obtain ⟨m₀, hm₀, h⟩ := pair_base_general hX d hd2 hdX A hA x₀ hcl
    refine ⟨m₀, hm₀, fun m hm V hV => ?_⟩
    obtain ⟨U, hU, hne, hp⟩ := h m hm V hV
    refine ⟨U, hU, hne, fun p hpU hpair b hb hbB => ?_⟩
    obtain ⟨hs0, ht0, hBcl, hBirr, hBdim⟩ := hp p hpU
    have hx₀ : x₀ ∈ HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField) :=
      ⟨((hV _).1 p.1.2).2.resolve_left hs0, ((hV _).1 p.2.2).2.resolve_left ht0⟩
    have hYd : topologicalKrullDim (closure ({y.1} : Set X)) = (d : WithBot ℕ∞) := by
      have := topologicalKrullDim_closure_codimOne hX hdX y
      simpa using this
    exact dim_closure_add_two_le hBirr hBcl hBdim hd2 isClosed_closure
      (fun hsub => hy (hsub hx₀)) hbB hb hYd
  · have hd : d = 1 := by omega
    subst hd
    obtain ⟨m₀, hm₀, h⟩ := pair_disjoint_general hX (by simpa using hdX) A hA x₀ hcl y hy
    refine ⟨m₀, hm₀, fun m hm V hV => ?_⟩
    obtain ⟨U, hU, hne, hp⟩ := h m hm V hV
    refine ⟨U, hU, hne, fun p hpU hpair b hb hbB => ?_⟩
    have hs0 : (p.1 : X.functionField) ≠ 0 := by simpa using hpair.li.ne_zero 0
    have ht0 : (p.2 : X.functionField) ≠ 0 := by simpa using hpair.li.ne_zero 1
    exact absurd hb (Set.disjoint_left.1 (hp p hpU hs0 ht0) hbB)

/-- Clause 2 for general `(s,t)`: the base locus meets `Y = closure {y}` in codimension `≥ 2`. -/
theorem codimTwo_open [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (y : CodimOne X) (hy : x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V →
        ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
          ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
            CodimTwoAt (HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField))
              y.1 := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨m₀, hm₀, h⟩ := codimTwo_bertini hX d hd1 hdX A hA x₀ hcl y hy
  refine ⟨m₀, hm₀, fun m hm V hV => ?_⟩
  obtain ⟨U, hU, hne, hp⟩ := h m hm V hV
  exact ⟨U, hU, hne, fun p hpU hpair b ⟨hb, hbB⟩ =>
    exists_between_of_dim f hdX y.1 b hb (hp p hpU hpair b hb hbB)⟩

end KLOS.NicePencil.GenPos

end
