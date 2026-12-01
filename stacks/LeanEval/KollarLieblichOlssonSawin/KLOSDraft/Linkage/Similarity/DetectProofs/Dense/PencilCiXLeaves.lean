module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXCm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXKerNormal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.Main

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The three genuinely geometric "general complete intersection" leaves behind `ci_good_surfaces`

`Lsim.ci_generic_good` (8.5.10) gives a Zariski dense set `T₀` of `s'` with `S = ⋂ Z(s'_j)`
irreducible of dimension `2`, `LefGoodSet` (so the reduced structure of `S` is a normal integral
surface) and the `D_x`-curve conditions.  `ci_good_surfaces` (`PencilCi.lean`) additionally needs
three things that do *not* follow from that data; each is a statement "for general `s'` ..." (a
`IsGeneric` set of `s'`, so the intersection with the dense `T₀` stays dense,
`IsGeneric.inter_zdense`).  Everything else in `GoodCI` is proved from `ci_generic_good`
(`PencilCiXMain.lean`): `Set.range ι = ciSet`, `GoodSurf.lef`, `dim = 2`, the codimension-one point
`w` with `ι '' closure {w} = D_x ∩ S` (dimension formula), and `NPVar` (`normal` from
`LefschetzGoodAux`, `proj` from `X` projective, and `algClosed` from the geometric irreducibility
leaf `ci_geomIrred_general`).

* `ci_cm_general`: `X` is Cohen-Macaulay along a general `S` (the non-CM locus of the normal, hence
  `S₂`, variety `X` has dimension `≤ n - 3 = c - 1`, so it is missed by `c` general ample
  divisors).
* `ci_ker_general`: the scheme-theoretic complete intersection `V(s'_1,…,s'_c)` is reduced for
  general `s'` (generically reduced by Bertini 10.1.16(3)/(4), and Cohen-Macaulay along `S` by
  `ci_cm_general`, hence `S₁`), i.e. `ι.ker = ciIdeal` for the reduced structure `ι`.
* `ci_geomIrred_general`: `S` is geometrically irreducible over `k` for general `s'`
  (`Bertini.Tuple.bertini_step_uniform` + `isGeneral_tuple_of_dense`, i.e. the geometric form of
  `bertini_tuple_irreducible`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Cohen-Macaulayness along a general complete intersection** (proved in
`PencilCiXCm.lean`).  `X` normal projective of dimension `n ≥ 3`, `c + 2 = n`: for `m'ⱼ ≫ 0`, `a ∣ m'ⱼ`, and general `s'`, `X` is
Cohen-Macaulay at every point of `⋂ Z(s'_j)`.  (True: a normal local ring of dimension `≤ 2` is
`S₂` hence CM, so the non-CM locus `N` of the excellent scheme `X` is closed of dimension `≤ n-3 =
c-1`; a general ample divisor cuts the dimension of each component of a closed set down by one
(Bertini 10.1.16(1) / `bertini_tuple`), so `c` general ones miss `N`.) -/
theorem ci_cm_general (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ G : Set (∀ j : Fin c, Γ(tpow X A (m' j), ⊤)),
        IsGeneric f (fun j : Fin c => tpow X A (m' j)) G ∧
        ∀ s' ∈ G, ∀ z ∈ ciSet (fun j : Fin c => tpow X A (m' j)) s',
          IsCohenMacaulayLocalRing (X.presheaf.stalk z) :=
  Cm.cm_general hX n hn hn3 A hA c hc

/-- **The complete intersection is reduced for general `s'`** (proved in `PencilCiXKerNormal.lean`).
Same hypotheses as `ci_cm_general`.  For general `s'`, every integral closed subscheme
`ι : Zs ⟶ X` with underlying set `⋂ Z(s'_j)` has `ι.ker = ciIdeal`, i.e. the scheme-theoretic
complete intersection `V(s'_1,…,s'_c)` is reduced.  (Bertini's theorem for normality,
`bertini_normal_ci`, applied to the normal variety `X`, makes `V(s'_1,…,s'_c)` normal for general
`s'`, in particular reduced.) -/
theorem ci_ker_general (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ G : Set (∀ j : Fin c, Γ(tpow X A (m' j), ⊤)),
        IsGeneric f (fun j : Fin c => tpow X A (m' j)) G ∧
        ∀ s' ∈ G, ∀ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs)
          (ι : Zs ⟶ X) (_ : IsClosedImmersion ι),
          Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s' →
          ι.ker = ciIdeal A m' s' :=
  by
  obtain ⟨M, hM⟩ := KerNormal.ker_general hX A hA
  exact ⟨1, one_pos, M, fun m' hm' => hM c m' fun i => (hm' i).1⟩

/-- **Leaf (geometric irreducibility of a general complete intersection).**  Same hypotheses as
`ci_cm_general`.  For general `s'`, every integral closed subscheme `ι : Zs ⟶ X` with underlying
set `⋂ Z(s'_j)` is geometrically irreducible over `k` (char `0`, `k` algebraically closed in `K(X)`;
the complete intersection of `c ≤ n - 2` general ample divisors is geometrically irreducible:
Bertini 10.1.16(1) over `k̄`, `bertini_step_uniform` + `isGeneral_tuple_of_dense`). -/
theorem ci_geomIrred_general (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ G : Set (∀ j : Fin c, Γ(tpow X A (m' j), ⊤)),
        IsGeneric f (fun j : Fin c => tpow X A (m' j)) G ∧
        ∀ s' ∈ G, ∀ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs)
          (ι : Zs ⟶ X) (_ : IsClosedImmersion ι),
          Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s' →
          GeometricallyIrreducible (ι ≫ f) :=
  GeomIrred.ci_geomIrred_main hX n hn A hA c hc

end KLOS.Lsim.Dense

end
