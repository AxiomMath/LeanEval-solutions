module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Diff
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Expansion
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.CurvesBertini
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.NumTrivial

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf of book 6.4.8 (6.4.3.4): the four proved standard facts

Let `n = d + 1 = dim X ≥ 2`.  Book 6.4.3.3–6.4.3.4: a `ℚ`-Cartier `D` with `(C·D) = 0` for all
curves `C` off a codimension-two `B` is numerically trivial.  Proof: for `m ≫ 0`, `A_m = H^m ⊗ M`
is ample; a general complete intersection curve `C_m` of members of `|A_m^k|` avoids `B` and has
`[C_m] = k^{n-1} (A_m^{n-1})`, so `(A_m^{d}·M) = 0` for `m ≫ 0`; this is a polynomial in `m`
whose top two coefficients are `(H^d·M)` and `d (H^{d-1}·M²)`; then 6.4.3.2 (Hodge index).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- Additivity of curve degrees: for invertible `L, L'` and `a b : ℕ` there is an invertible `M`
(namely `L^{⊗a} ⊗ L'^{⊗(-b)}`) with `deg_M = a deg_L - b deg_L'` on every curve.
Intended proof: `cycleDegree_eq_intersectionNumber` (`d = 1`) and
`intersectionNumber_tensor` / `intersectionNumber_update_tensorPower` of StacksDraft
(`Variety/NumericalIntersections/Additivity.lean`, `Positivity.lean`), with `deg_{L^{-1}} = -deg_L`
from `deg_{L⊗L^{-1}} = deg_𝒪 = 0`. -/
theorem exists_diff (a b : ℕ) (L L' : Inv X) :
    ∃ M : Inv X, ∀ c : X, height c = 1 →
      cdeg f M c = (a : ℤ) * cdeg f L c - b * cdeg f L' c :=
  exists_diff_proof a b L L'

/-- Polynomial expansion (book 6.4.3.3, multilinearity of the intersection numbers).  For `H, M`
invertible with `H` ample, there are invertible sheaves `A_m` (namely `H^{⊗m} ⊗ M`), ample for
`m ≫ 0` (Serre: `H^m ⊗ M` is ample for `m ≫ 0`; StacksDraft ampleness 0B5U), and an integer
polynomial `P` with `(A_m^d · M) = P(m)` whose coefficients of `m^d`, `m^{d-1}` are `(H^d·M)`
and `d·(H^{d-1}·M·M)`.  Proof: multilinearity (`intersectionNumber_update_tensor`) and
symmetry (`intersectionNumber_vecCons_comm`) of the intersection numbers. EXTERNAL (E8). -/
theorem exists_expansion (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (H M : Inv X) (hH : Scheme.Modules.IsAmple X H.1) :
    ∃ (A : ℕ → Inv X) (P : Polynomial ℤ), (∃ m₀ : ℕ, ∀ m ≥ m₀, Scheme.Modules.IsAmple X (A m).1) ∧
      P.coeff d = inum f (d + 1) hdX.le (fam H M (d + 1) d) ∧
      P.coeff (d - 1) = d * inum f (d + 1) hdX.le (fam H M (d + 1) (d - 1)) ∧
      ∀ m : ℕ, inum f (d + 1) hdX.le (fam (A m) M (d + 1) d) = P.eval (m : ℤ) :=
  exists_expansion_proof d hd1 hdX H M hH

/-- Bertini (book 6.4.3.3 + 6.4.3.4, E1): for an ample `A` on a normal projective variety of
dimension `d + 1 ≥ 2` and a closed `B` of codimension `≥ 2` there is an irreducible curve `c`
disjoint from `B` which is (with multiplicity `μ`) a complete intersection of `d` general
members of `|A^{⊗k}|` (`k = N^{1/d}`): `μ · deg_M(c) = N (A^d · M)` for all invertible `M`.
EXTERNAL (Bertini irreducibility 10.1.3/10.1.15, generic reducedness, `[C] = k^d A^d`). -/
theorem exists_curve (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (A : Inv X) (hA : Scheme.Modules.IsAmple X A.1) (B : Set X)
    (hB : IsCodimTwo B) :
    ∃ c : X, height c = 1 ∧ Disjoint (closure {c}) B ∧ ∃ N μ : ℕ, 0 < N ∧ 0 < μ ∧
      ∀ M : Inv X, (μ : ℤ) * cdeg f M c = N * inum f (d + 1) hdX.le (fam A M (d + 1) d) :=
  exists_curve' f d hd1 hdX hX A hA B hB

/-- Bertini for a pencil (variant of `exists_curve`): the complete-intersection curve may moreover
be chosen in no member of the pencil `𝒟` (a general such curve through a point outside the base
locus is not contained in the unique member through that point; the curves inside members form a
proper closed subfamily of the parameter space).  EXTERNAL (E1). -/
theorem exists_curve_pencil (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (A : Inv X) (hA : Scheme.Modules.IsAmple X A.1)
    (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ c : X, height c = 1 ∧ Disjoint (closure {c}) B ∧ (∀ D ∈ 𝒟, c ∉ tSupp D) ∧
      ∃ N μ : ℕ, 0 < N ∧ 0 < μ ∧
      ∀ M : Inv X, (μ : ℤ) * cdeg f M c = N * inum f (d + 1) hdX.le (fam A M (d + 1) d) :=
  exists_curve_pencil' f d hd1 hdX hX A hA 𝒟 B hB

/-- Book 6.4.3.2 (Hodge index, via hyperplane sections and normalisation), `H`
ample, `M` invertible with `(H^d·M) = 0 = (H^{d-1}·M²)` is numerically trivial.  For `d = 1` this
is `hodge_index_surface` (proved in `Surface.lean`, not imported here, see there).  For `d ≥ 2`: cut with `d-1` general members of
`|H^m ⊗ I_C|` through a given curve `C` to get a surface `S ⊇ C`, normalise, apply
`hodge_index_surface` on `S̃`, use `deg(C̃/C) ≥ 1`. EXTERNAL (E8, E1). -/
theorem numTrivial_of_zero (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (H M : Inv X) (hH : Scheme.Modules.IsAmple X H.1)
    (h1 : inum f (d + 1) hdX.le (fam H M (d + 1) d) = 0)
    (h2 : inum f (d + 1) hdX.le (fam H M (d + 1) (d - 1)) = 0) :
    ∀ z : X, height z = 1 → cdeg f M z = 0 :=
  numTrivial_of_zero' d hd1 hdX hX H M hH h1 h2

end KLOS.P648.Hodge

end
