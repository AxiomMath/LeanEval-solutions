module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDLeafA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDLeafB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDLeafC

set_option maxSynthPendingDepth 3

/-!
# Sorried leaves for `exists_refCurve_residueDeg` / `phi_ratio` (book 6.4.2, 6.2.4, 6.2.6)

* `fibre_weighted_card` (A): for a dominant, quasi-finite `g : C → Γ` of integral curves over `k`
  (char 0) the fibre over all but finitely many closed points `t` is finite, consists of closed
  points, and `Σ_{z ∈ g⁻¹ t} [κ(z):k] = [κ(t):k] · [K(C):K(Γ)]`.
  Proof: over a dense open `U` (complement finite, `dim Γ = 1`) `g` is finite étale of rank
  `[K(C):K(Γ)]` (`KLOS.Split.exists_affine_finite_etale`, `fieldDeg_eq_finrank`); the fibre over a
  closed `t ∈ U` is `Spec` of the finite étale `κ(t)`-algebra `B ⊗ κ(t)` of rank `n`, hence a
  product of finite separable extensions `κ(z)/κ(t)` whose degrees add up to `n`; multiply by
  `[κ(t):k]` (tower law).
* `cycleDegree_closedPoint` (B): `deg_L` of a closed point is its residue degree.
* `residueDegree_comp_closedImmersion` (B'): residue degrees are unchanged under closed immersions.
* `exists_bounded_closed_points` (C): infinitely many closed points of bounded residue degree
  (Noether normalization on an affine open, `k` infinite).
* `RDDominant.exists_posTDeg_curve` (D): a curve missing the base locus with `tDeg > 0` (generic point if
  `dim X = 1`; otherwise from `cycle_curves`, `cartier_restriction` and positivity of `deg_L`).

All of A, B, C are now proved (files `RDLeaf{A,B,C}.lean`, `RDA_*`, `RDC_*`).
-/
