module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Conic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.PolePair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.HeightTwo
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.TwoDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.FinGen
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Valuation.ValuationSubring

set_option maxSynthPendingDepth 3

/-!
# Abhyankar's lemma, local algebraic form (book 6.1.12, [Kol96, VI.1.9])

Let `R` be a regular local `k`-algebra essentially of finite type with residue field finite over
`k` (the local ring of a closed point of a `k`-variety), `K = Frac R`, and `F ⊂ K` of transcendence
degree one over `k`, with `k` algebraically closed in `F` (the function field of a curve `C`).
If the rational map `Spec R ⇢ C` is *not defined* at the closed point — no place `V` of `F`
(a proper valuation subring containing `k`) has `V ⊆ R` — then `C` has geometric genus `0`.

Proof (book): `Γ ⊂ Spec R × C` the closure of the graph; by Zariski's main theorem the fibre over
the closed point is all of `C_{κ}`; by Abhyankar (the fibre of a proper birational morphism over a
regular point is rationally chain connected, proved by resolving to a sequence of blow-ups of regular
centres) a curve dominated by it has genus `0`. **Not formalised; this is the main missing piece.**
-/

@[expose] public noncomputable section

universe u v

namespace KLOS

/-- **Abhyankar's lemma, pencil form.**

*Universe note (statement change, reported to klos-B-lead).*  The original statement had a free universe
`w` in `IsGeomRational.{u, v, w}`; that is false for `w < u` (the algebraically closed field `E : Type w`
must receive `k : Type u`, which is impossible for a large `k`).  We prove it with the algebraically
closed field `E = \bar{L'}` living in the universe `v` of `K`, i.e. `IsGeomRational.{u, v, v}`; all uses
(`IsGeomRational.{u, u, u}` in `Assembly.lean`) are instances of this.

Proof (see `blueprint/B-abhyankar.md`): `F ∩ R` is not a valuation ring, so there is `t ∈ F` with
`t, t⁻¹ ∉ R` (`exists_pole_pair`); localising at a height-two prime over `(a, b)`, `t = a/b`, gives a
two-dimensional regular local ring `S` with the same property (`exists_regular_dim_two`); the two-dimensional
case is `isGeomRational_of_two_dim` (a divisorial valuation over the pencil, Zariski's theorem on its
residue field, Lüroth). -/
theorem isGeomRational_of_regularLocal_undefined {k : Type u} [Field k] [CharZero k]
    (R : Type v) [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularLocalRing R] [Algebra k R]
    [Algebra.EssFiniteType k R] [Module.Finite k (IsLocalRing.ResidueField R)]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
    [IsScalarTower k R K] (F : IntermediateField k K) (h1 : Algebra.trdeg k F = 1)
    (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    (hundef : ∀ V : ValuationSubring F, V ≠ ⊤ → (algebraMap k F).range ≤ V.toSubring →
      ¬ ∀ v ∈ V, algebraMap F K v ∈ Set.range (algebraMap R K)) :
    IsGeomRational.{u, v, v} F := by
  obtain ⟨t, htF, ht1, ht2⟩ := Abh.exists_pole_pair (R := R) (K := K) F h1 hundef
  obtain ⟨S, hloc, hreg, hdim, hfrac, hk, hS1, hS2⟩ :=
    Abh.exists_regular_dim_two (k := k) (R := R) (K := K) t ht1 ht2
  have hfg : (⊤ : IntermediateField k F).FG :=
    Abh.fg_intermediateField (Abh.fg_fractionField_of_essFiniteType (k := k) (R := R) (K := K)) F
  exact Abh.isGeomRational_of_two_dim S hdim hfrac hk F h1 halg hfg t htF hS1 hS2

end KLOS

end
