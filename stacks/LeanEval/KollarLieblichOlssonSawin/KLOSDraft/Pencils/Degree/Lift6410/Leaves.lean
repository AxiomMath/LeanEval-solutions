module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CycleCurves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.ResidueDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestriction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.IntercompsHeight

set_option maxSynthPendingDepth 3

/-!
# Sorried leaves for book 6.4.10 (`liftDeg_cycleDegree`), cluster P-deg

Standing setting: `X` an `NPVar` (normal projective variety over `k`, char 0), `𝒟` a `ℚ`-Cartier
non-composite algebraic t-pencil (`IsQCartierPencil`) with base locus `B`, `L` ample.

The proof of `liftDeg_cycleDegree` (in `Lift6410/Main.lean`) combines:

* `exists_residueDeg` (L1): `Σ_{w ∈ C∩D} deg w = e_D · tDeg C` for a curve `C` missing `B` and
  almost all `D`, where `e_D = [κ(λ_D) : k]` is the residue degree of the point `λ_D` of the
  parameter curve under `D`; the `e_D` are `≥ 1` with an infinite sublevel set.
* `cartier_restriction` (L2): the Cartier-restriction formula (book 6.4.12):
  `m_D · Φ_z(D) = (N_D · L^{s} · Z)` for `N_D = 𝒪(m_D Δ_D)`, almost all `D`, any `z` of height `s+1`
  in general position (reducedness of `Z ∩ D_λ` and Cartier-ness of `Δ_λ` at the generic points of
  its components, for almost all `λ`).
* `interComps_height` (L3): components of `Z ∩ D` have height `s` (Krull + `ℚ`-Cartier).
* `cycle_curves` (L4): `(nL)^s · Z` is a cycle of curves missing `B`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- (L1) Book 6.4.2/6.2.6/6.2.4: on a curve `C` missing `B`, for almost all `D ∈ 𝒟`,
`Σ_{w ∈ C ∩ D} deg w = e_D · tDeg C`, where `e_D ≥ 1` is the degree over `k` of the residue field
of the point of the parameter curve below `D` (each such point of degree `e` has `tDeg C` points
above it, all of residue degree `e`, in the completely split case, and total degree `e · deg(C →
C')` in general). The `e_D` take a value `≤ E` for infinitely many `D` (a finite map of the
parameter curve to `ℙ¹` and the infinitely many `k`-points of `ℙ¹`). -/
theorem exists_residueDeg (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ e : 𝒟 → ℕ, (∀ D, 1 ≤ e D) ∧ (∃ E : ℕ, {D | e D ≤ E}.Infinite) ∧
      ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → tDeg 𝒟 c ≠ ⊤ →
        ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
          Phi k f L D.1 c = (e D : ℝ) * ((tDeg 𝒟 c).toNat : ℝ) :=
  RD.exists_residueDeg_of_nodes hX d hdX L hL 𝒟 hQ B hB

/-- (L2) Book 6.4.12 (Cartier restriction): for almost all `D ∈ 𝒟` the fibre divisor `Δ_D` is
`[y]` for `D = {y}`, and `N_D = 𝒪_X(m_D Δ_D)` satisfies, for every `z` of height `s + 1` in general
position, `m_D · Σ_{w ∈ Z∩D} deg_L w = (N_D · L^s · Z)` for almost all `D` (the exceptional set
depends on `z`: reducedness of `Z ∩ D` and Cartier-ness of `Δ_D` at the generic points of the
components of `Z ∩ D`, both for almost all `D`). -/
theorem cartier_restriction (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ (N : 𝒟 → InvMod X) (m : 𝒟 → ℕ), (∀ D, 0 < m D) ∧
      ∀ (s : ℕ) (z : X), height z = ((s + 1 : ℕ) : ℕ∞) → InGeneralPosition 𝒟 B z →
        ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
          (m D : ℝ) * Phi k f L D.1 z = (mixedDeg k f (N D).M L z s : ℝ) :=
  CR.cartier_restriction_of_nodes hX L 𝒟 hQ B hB

/-- (L3) Book 6.4.10: for almost all `D ∈ 𝒟` (`D = {y}` with `[y]` `ℚ`-Cartier) every component of
`Z ∩ D` has height `s` if `Z = closure {z}` has height `s + 1 ≥ 2` and lies in no member. -/
theorem interComps_height (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) :
    ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex → ∀ (s : ℕ) (z : X), 1 ≤ s →
      height z = ((s + 1 : ℕ) : ℕ∞) → InGeneralPosition 𝒟 B z →
        ∀ w ∈ interComps D.1 z, height w = (s : ℕ∞) :=
  KLOS.Pdeg.interComps_height_aux hX 𝒟 hQ B hB

/-- (L4) For an ample `L` and `Z = closure {z}` of dimension `s + 1 ≥ 2` meeting the closed set `B`
in codimension `≥ 2` (inside `Z`), there is `n > 0` and curves `C_i` missing `B` and in general position for `𝒟` (in no member; choose the sections avoiding the generic points of the finitely many components at each step and not cutting a member out of the surface at the last step) with multiplicities
`m_i` such that `n^s (N · L^s · Z) = Σ m_i (N · C_i)` for all invertible `N`
(`(nL)^s · Z = Σ m_i [C_i]` by `s` general sections in `|nL|` avoiding `B ∩ Z`). -/
theorem cycle_curves (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟)
    (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (s : ℕ) (hs : 1 ≤ s) (z : X) (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzD : ∀ D ∈ 𝒟, z ∉ tSupp D)
    (hzB : ∀ b ∈ closure {z} ∩ B, ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (c : ι → X) (m : ι → ℕ), 0 < n ∧
      (∀ i, IsCurvePt (c i) ∧ Disjoint (closure {c i}) B ∧ InGeneralPosition 𝒟 B (c i)) ∧
      ∀ N : InvMod X, (n : ℤ) ^ s * mixedDeg k f N.M L z s =
        ∑ i, (m i : ℤ) * mixedDeg k f N.M L (c i) 0 :=
  CC.cycle_curves_of_step hX L hL 𝒟 hQ B hB s hs z hz hzD hzB

end KLOS.Lift6410

end
