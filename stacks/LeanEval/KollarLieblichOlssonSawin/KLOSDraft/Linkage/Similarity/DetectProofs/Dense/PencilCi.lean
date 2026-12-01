module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXMain

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Step (1) of 8.5.12: a dense set of good complete-intersection surfaces

`Lsim.ci_generic_good` (8.5.10, `DetectProofs/Ci.lean`) produces, for `mᵢ ≫ 0` divisible by `a`, a
Zariski dense set of `s'` whose complete intersection `S = ⋂ Z(s'_j)` is irreducible of dimension
`n - c = 2`, `LefGoodSet` (an integral closed subscheme `Zs ⊂ X`, normal, with `LefschetzGoodAux`)
and meets each `D_x` in an irreducible curve.  The pencil step needs four things more, all of which
hold for *general* `s'` (they are open conditions on the base of the family of complete
intersections, so they are compatible with density):

* `NPVar Zs k (ι ≫ f)` (normal, **geometrically integral**, projective): `bertini_16_geomReduced`;
* `Zs` is the *scheme-theoretic* complete intersection (generically reduced: Bertini; CM: generic
  reducedness + `S₁`), i.e. `ι.ker = ciIdeal`;
* `X` is Cohen-Macaulay at the points of `Zs` (the non-CM locus of the normal variety `X` has
  codimension `≥ 3`, i.e. dimension `≤ n - 3 = c - 1`, so `c` general ample divisors miss it), so
  `s'` is a regular sequence along `Zs` and the Koszul complex resolves `ℐ_{Zs}`;
* the curve `D_x ∩ S` has a (unique) generic point `w`, a codimension-one point of `Zs`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **(Strengthening of `ci_generic_good`, 8.5.10; now proved from it.)**  There are `a, M` such
that for all `m'` with `M ≤ m'ᵢ`, `a ∣ m'ᵢ`, the set of `s'` having a good model `GoodCI` (see
`CIWit`) is Zariski dense.

Proof: `ci_generic_good` gives a dense set `T₀` with irreducibility, `dim = 2`, `LefGoodSet` and the
`D_x`-curve conditions.  The three general-position leaves of `PencilCiXLeaves.lean`
(`ci_cm_general`, `ci_ker_general`, `ci_geomIrred_general`) give generic sets; their intersection
with `T₀` is dense (`IsGeneric.inter_zdense`), and every `s'` in it has a good model by
`goodCI_of_data` (`PencilCiXMain.lean`: everything else in `CIWit` is derived from the data). -/
theorem ci_good_surfaces (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X)) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      IsZDense f (fun j : Fin c => tpow X A (m' j)) {s' | GoodCI f A xs m' s'} := by
  obtain ⟨a0, ha0, M0, h0⟩ := Lsim.ci_generic_good hX n hn A hA c (by omega) (by omega) xs
  obtain ⟨a1, ha1, M1, h1⟩ := ci_cm_general hX n hn hn3 A hA c hc
  obtain ⟨a2, ha2, M2, h2⟩ := ci_ker_general hX n hn hn3 A hA c hc
  obtain ⟨a3, ha3, M3, h3⟩ := ci_geomIrred_general hX n hn hn3 A hA c hc
  refine ⟨a0 * a1 * a2 * a3, by positivity, max (max M0 M1) (max M2 M3), fun m' hm => ?_⟩
  have hm0 : ∀ i, M0 ≤ m' i ∧ a0 ∣ m' i := fun i => ⟨le_trans (by omega) (hm i).1,
    (dvd_trans (⟨a1 * a2 * a3, by ring⟩ : a0 ∣ a0 * a1 * a2 * a3) (hm i).2)⟩
  have hm1 : ∀ i, M1 ≤ m' i ∧ a1 ∣ m' i := fun i => ⟨le_trans (by omega) (hm i).1,
    (dvd_trans (⟨a0 * a2 * a3, by ring⟩ : a1 ∣ a0 * a1 * a2 * a3) (hm i).2)⟩
  have hm2 : ∀ i, M2 ≤ m' i ∧ a2 ∣ m' i := fun i => ⟨le_trans (by omega) (hm i).1,
    (dvd_trans (⟨a0 * a1 * a3, by ring⟩ : a2 ∣ a0 * a1 * a2 * a3) (hm i).2)⟩
  have hm3 : ∀ i, M3 ≤ m' i ∧ a3 ∣ m' i := fun i => ⟨le_trans (by omega) (hm i).1,
    (dvd_trans (⟨a0 * a1 * a2, by ring⟩ : a3 ∣ a0 * a1 * a2 * a3) (hm i).2)⟩
  obtain ⟨G1, hG1, hP1⟩ := h1 m' hm1
  obtain ⟨G2, hG2, hP2⟩ := h2 m' hm2
  obtain ⟨G3, hG3, hP3⟩ := h3 m' hm3
  have hdense := IsGeneric.inter_zdense (IsGeneric.inter hG1 (IsGeneric.inter hG2 hG3)) (h0 m' hm0)
  refine hdense.mono ?_
  rintro s' ⟨⟨hs1, hs2, hs3⟩, hT0⟩
  exact goodCI_of_data hX n A c hc xs m' s' hT0 (hP1 s' hs1) (hP2 s' hs2) (hP3 s' hs3)

end KLOS.Lsim.Dense

end
