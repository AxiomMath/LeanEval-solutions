module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.GeomReduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.SmoothOff
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Irreducible

set_option maxSynthPendingDepth 3

/-!
# Bertini for ample divisors containing a closed subscheme (book 10.1.16)

`k` of characteristic `0` (so infinite), `X` proper over `k` (the book: projective variety),
`L = 𝒪(H)` ample, `W ⊆ X` closed subscheme, `Z_i` (`i < r`) integral closed subvarieties of
dimension `≥ 2` not contained in `W`. `V_n(W) = vanishingSections k f W L n ⊆ Γ(X, L^n)` is the
linear system `|nH|(-W)` of divisors containing `W`. For `n ≫ 0` and *general* `s ∈ V_n(W)`:

1. `Z(s) ∩ (Z_i ∖ W)` is irreducible;
2. if `Z_i` is geometrically reduced so is `Z(s) ∩ (Z_i ∖ W)` (the reducedness proof lives in
   `Bertini/Reduced*.lean`; here only the interface);
3. `Z(s) ∩ (Z_i^{sm} ∖ W)` is smooth;
4. (if `X` and `W` are regular at the generic points of `W`) `Z(s)` is regular there.

`bertini_16` collects (1)–(3). Used by book 4.2.4(2) (`Z = X`, `W = {z}`) and 8.2.1.5, 8.6.2.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] {L : X.Modules} [IsInvertibleModule X L]

/-- **Book 10.1.16(1)**. -/
theorem bertini_16_irreducible (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData)
    {r : ℕ} (Z : Fin r → X.IdealSheafData) (hZint : ∀ i, IsIntegral (Z i).subscheme)
    (hZdim : ∀ i, (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Z i).subscheme)
    (hZW : ∀ i, ¬ ((Z i).support : Set X) ⊆ W.support) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ i, IsIrreducible
          (((Z i).support ∩ zeroLocus (tensorPowModule X L n) (sec s) : Set X) \ W.support)) :=
  S16.exists_irreducible_general f hL W Z hZint hZdim hZW

/-- **Book 10.1.16(2)** (geometric reducedness of the sections of geometrically reduced
subvarieties off `W`; char 0 so equivalent to reducedness; see `Bertini/Reduced*.lean`). -/
theorem bertini_16_geomReduced (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData)
    {r : ℕ} (Z : Fin r → X.IdealSheafData)
    (hZred : ∀ i, GeometricallyReduced ((Z i).subschemeι ≫ f)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ i, GeometricallyReduced (offBaseHom f
          (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) W)) :=
  S16.exists_geomReduced_general f hL W Z hZred

/-- **Book 10.1.16(3)**: smoothness of `Z(s) ∩ (Z_i^{sm} ∖ W)`: at every point `p` of
`Z_i ∩ Z(s)` off `W` lying over a point of `Z_i` where `Z_i` is smooth, `Z_i ∩ Z(s)` is smooth. -/
theorem bertini_16_smooth (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData)
    {r : ℕ} (Z : Fin r → X.IdealSheafData) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ i, ∀ p : (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
          (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p ∉ W.support →
          ∀ q : (Z i).subscheme,
            (Z i).subschemeι q = (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p →
            SmoothAt ((Z i).subschemeι ≫ f) q →
            SmoothAt ((Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι ≫ f) p) :=
  S16.exists_smooth_general f hL W Z

/-- **Book 10.1.16(4)**: if `X` and `W` are regular at the generic points of (the components of)
`W`, then so is a general `Z(s)`, `s ∈ V_n(W)`. -/
theorem bertini_16_regular (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ w : X, w ∈ W.support →
          (∀ w' ∈ (W.support : Set X), w ∈ closure {w'} → w' = w) →
          IsRegularLocalRing (X.presheaf.stalk w) →
          (∀ q : W.subscheme, W.subschemeι q = w → IsRegularLocalRing (W.subscheme.presheaf.stalk q)) →
          ∀ p : (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme,
            (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subschemeι p = w →
            IsRegularLocalRing ((zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).subscheme.presheaf.stalk p)) :=
  S16.exists_regular_general f hL W

/-- **Book 10.1.16**, items (1)–(3) combined (proved from the items). -/
theorem bertini_16 (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData)
    {r : ℕ} (Z : Fin r → X.IdealSheafData) (hZint : ∀ i, IsIntegral (Z i).subscheme)
    (hZdim : ∀ i, (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Z i).subscheme)
    (hZW : ∀ i, ¬ ((Z i).support : Set X) ⊆ W.support)
    (hZred : ∀ i, GeometricallyReduced ((Z i).subschemeι ≫ f)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s =>
          (∀ i, IsIrreducible
            (((Z i).support ∩ zeroLocus (tensorPowModule X L n) (sec s) : Set X) \ W.support)) ∧
          (∀ i, GeometricallyReduced (offBaseHom f
            (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) W))) := by
  obtain ⟨a, ha⟩ := bertini_16_irreducible f hL W Z hZint hZdim hZW
  obtain ⟨b, hb⟩ := bertini_16_geomReduced f hL W Z hZred
  refine ⟨max a b, fun n hn _ => ?_⟩
  exact (ha n (le_trans (le_max_left _ _) hn)).and (hb n (le_trans (le_max_right _ _) hn))

end KLOS.Bertini

end
