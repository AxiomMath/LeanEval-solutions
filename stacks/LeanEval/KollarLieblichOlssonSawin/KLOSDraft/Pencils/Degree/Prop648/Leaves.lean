module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.QCartierGP
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Main
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Main
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Main
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.Main

set_option maxSynthPendingDepth 3

/-!
# Leaves of book 6.4.8 (cluster P-deg, `exists_proportional_of_family`, `isAmple_of_proportional`)

One proved leaf per book claim; the two nodes in `Degree/Nodes.lean` are wired from these in
`Prop648/Wire.lean`.

* `qCartierPencil_of_generalPosition` — 6.4.8: a pencil in general position for the finitely many
  non-`ℚ`-Cartier centres has `ℚ`-Cartier fibres (E9, 10.3.19–20; the fibre is Cartier off the base
  locus).
* `exists_invertible_tDeg` — 6.2.6 + the bridge `Δ ↦ 𝒪(mΔ)`: for a `ℚ`-Cartier pencil there is an
  invertible `L` (nef) with `tDeg ∝ deg_L` on curves missing the base locus.
* `degree_proportional_of_off_codimTwo` — 6.4.3.4 (Kleiman + Hodge index): proportionality of
  `deg_L`, `deg_L'` on curves off a codimension-two closed set propagates to all curves.
* `isAmple_of_cycleDegree_pos` — Nakai–Moishezon.
* `cycleDegree_pos_step` — the induction step of the ampleness proof of 6.4.8
  (`(L^r·Z) = c⁻¹ (L^{r-1}·(D_c·Z))`, a sum of positive multiples of `(L^{r-1}·W)`).
* `height_le_of_dim` — heights are bounded by the dimension (proved).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- Heights are bounded by the dimension. -/
theorem height_le_of_dim (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (z : X) : height z ≤ (d + 1 : ℕ) := by
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.isProper
  have h := KLOS.height_add_coheight_eq (f := f) z
  rw [hdX] at h
  have h' : ((d + 1 : ℕ) : ℕ∞) = height z + coheight z := by
    have := WithBot.coe_injective (h.trans (WithBot.coe_add _ _).symm)
    exact_mod_cast this
  rw [h']
  exact le_self_add

section

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **Book 6.4.8** (E9): an algebraic t-pencil in general position for the (finitely many)
non-`ℚ`-Cartier centres `E` is a non-composite pencil with `ℚ`-Cartier fibres. -/
theorem qCartierPencil_of_generalPosition (hX : NPVar X k f) (E : Finset X)
    (hE : ∀ D : Div X, D.IsFin → ∀ w : X,
      Maximal (fun S : Set X => IsIrreducible S ∧
        S ⊆ {x | ¬ ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x}) (closure {w}) → w ∈ E)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsAlgTPencil f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    (hGP : ∀ e ∈ E, InGeneralPosition 𝒟 B e) : IsQCartierPencil f 𝒟 :=
  KLOS.Pdeg.qCartierPencil_aux hX E hE 𝒟 h𝒟 B hB hGP

/-- **Book 6.2.6 + bridge** (needs the corrected `tDeg`, finite-intersection convention). -/
theorem exists_invertible_tDeg (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (𝒟 : Set (Set (CodimOne X)))
    (hQ : IsQCartierPencilCof f 𝒟) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      (∀ c : X, IsCurvePt c → Disjoint (closure {c}) B → 0 ≤ cycleDegree k f L c) ∧
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
        (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) :=
  KLOS.P648.TDeg.exists_invertible_tDeg_main hX 𝒟 hQ B hB

/-- **Book 6.4.3.4** (Kleiman, Hodge index 6.4.3.2). -/
theorem degree_proportional_of_off_codimTwo (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L L' : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L'] (a b : ℕ) (B : Set X)
    (hB : IsCodimTwo B)
    (h : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (a : ℤ) * cycleDegree k f L c = b * cycleDegree k f L' c) :
    ∀ c : X, IsCurvePt c → (a : ℤ) * cycleDegree k f L c = b * cycleDegree k f L' c :=
  KLOS.P648.Hodge.degree_proportional hX d hd1 hdX ⟨L, inferInstance⟩ ⟨L', inferInstance⟩ a b B hB h

/-- **Nakai–Moishezon** on a projective variety. -/
theorem isAmple_of_cycleDegree_pos (hX : NPVar X k f) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hpos : ∀ z : X, 1 ≤ height z → 0 < cycleDegree k f L z) : Scheme.Modules.IsAmple X L :=
  KLOS.P648.NM.isAmple_of_cycleDegree_pos_aux hX L hpos

/-- **Book 6.4.8, induction step of the ampleness proof.**  `𝒟` is `ℚ`-Cartier with
`q·tDeg = p·deg_L` off its base locus `B`, `z` (of height `r ≥ 2`) lies in no member and meets `B`
in codimension `≥ 2`, and `L` is positive on all subvarieties of dimension `r-1`; then `L` is
positive on `Z`. -/
theorem cycleDegree_pos_step (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞))
    (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d + 1)
    (hlow : ∀ w : X, height w = ((r - 1 : ℕ) : ℕ∞) → 0 < cycleDegree k f L w)
    (z : X) (hz : height z = r) (hGP : InGeneralPosition 𝒟 B z) : 0 < cycleDegree k f L z :=
  Step.cycleDegree_pos_step_aux hX d hd1 hdX L 𝒟 hQ B hB p q hp hq hpq r hr2 hrd hlow z hz hGP

end

end KLOS.P648

end
