module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.General
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Avoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.BaseFree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# Bertini input for 6.5.9*, divisor-level statements (cluster P-lin, `Generation/FreshPair/`)

For an ample divisor `A` on a normal projective variety `X` of dimension `≥ 2` over a field `k` of
characteristic `0` algebraically closed in `K(X)`:

* `exists_geomIntegral_member`: for `m ≫ 0` a general member of `|mA|` is a geometrically integral
  prime divisor, avoiding any finite set of prime divisors;
* `exists_geomIntegral_residual`: for a prime divisor `P` and `m ≫ 0` a general member of
  `|mA - P|` is a geometrically integral prime divisor `G ≠ P`, i.e. `P + G ∈ |mA|`, avoiding any
  finite set.

Both follow from the "general section" statements of `General.lean` (Bertini, Serre vanishing) and
the Zariski toolkit of `Zariski.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem linEquiv_of_divisorOf {D E : Div X} {g : X.functionField} (hg : g ≠ 0)
    (h : divisorOf g + E = D) : LinEquiv X D E :=
  ⟨g, hg, fun x => by
    have := congrFun h x
    simp only [Pi.add_apply] at this
    show X.ord g x.1 = D x - E x
    have h2 : divisorOf g x = X.ord g x.1 := rfl
    omega⟩

/-- Mobility of an ample divisor: a section of `𝒪(E)` nonvanishing at `y`. -/
theorem exists_mobile {κ : Type u} [Field κ] [Algebra κ X.functionField] [IsNormal X]
    (hκ : IsConstantField X κ) {A : Div X} (hA : IsBasisAmple X A) {m : ℕ} (hm : 1 ≤ m)
    (y : CodimOne X) :
    ∃ g : L κ (m • A), (g : X.functionField) ≠ 0 ∧ (divisorOf (g : X.functionField) + m • A) y = 0 := by
  obtain ⟨E, hEy⟩ := hA.2.1 m hm y.1
  obtain ⟨h, h0, hh⟩ := E.2.2
  have hdiv : ∀ x : CodimOne X, (divisorOf h + m • A) x = E.1 x := fun x => by
    have := hh x
    show X.ord h x.1 + (m • A) x = E.1 x
    simp only [Pi.sub_apply] at this
    omega
  have hmem : h ∈ L κ (m • A) := by
    rw [mem_L κ hκ]
    exact Or.inr fun x => by rw [hdiv x]; exact E.2.1 x
  refine ⟨⟨h, hmem⟩, h0, ?_⟩
  show (divisorOf h + m • A) y = 0
  rw [hdiv y]
  by_contra hne
  exact hEy (Set.mem_biUnion (x := y) hne (subset_closure rfl))

theorem exists_geomIntegral_member [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {A : Div X} (hA : IsBasisAmple X A) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ F : Finset (CodimOne X), ∃ H : CodimOne X, H ∉ F ∧
      IsGeomIntegralDiv f H ∧ LinEquiv X (Div.ofSet {H}) (m • A) := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨n₀, hn₀, h⟩ := exists_open_member hX d hd1 hdX hA
  refine ⟨n₀, hn₀, fun m hm F => ?_⟩
  obtain ⟨U, hU, hUne, hUp⟩ := h m hm
  have hm1 : 1 ≤ m := le_trans hn₀ hm
  have hAm : IsBasisAmple X (m • A) := hA.smul hm1
  haveI : FiniteDimensional k (L k (m • A)) := finiteDimensional_L hX.normal f hX.proj k hc hAm
  have hT : ∀ y ∈ F, vanSub (κ := k) (m • A) y ≠ ⊤ := fun y _ => by
    obtain ⟨g, hg0, hgy⟩ := exists_mobile hc hA hm1 y
    exact vanSub_ne_top hc g hg0 hgy
  obtain ⟨g, hgU, hgT⟩ := exists_mem_isZariskiOpen_avoid F _ hT hU hUne
  obtain ⟨hg0, H, hH, hdiv⟩ := hUp g hgU
  refine ⟨H, fun hHF => hgT H hHF ?_, hH, linEquiv_of_divisorOf hg0 hdiv⟩
  show (g : X.functionField) ∈ L k (m • A - Div.ofSet {H})
  rw [mem_L k hc]
  refine Or.inr fun y => ?_
  have := congrFun hdiv y
  simp only [Pi.add_apply] at this ⊢
  simp only [Pi.sub_apply]
  omega

theorem exists_geomIntegral_residual [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {A : Div X} (hA : IsBasisAmple X A)
    (P : CodimOne X) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ F : Finset (CodimOne X), ∃ G : CodimOne X, G ∉ F ∧
      G ≠ P ∧ IsGeomIntegralDiv f G ∧ LinEquiv X (Div.ofSet {P, G}) (m • A) := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨n₀, hn₀, h⟩ := exists_open_residual hX d hd1 hdX hA P
  obtain ⟨n₁, hn₁, h'⟩ := residual_base_free hX hA P
  refine ⟨max n₀ n₁, le_trans hn₀ (le_max_left _ _), fun m hm F => ?_⟩
  obtain ⟨U, hU, hUne, hUp⟩ := h m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans hn₀ (le_trans (le_max_left _ _) hm)
  have hAm : IsBasisAmple X (m • A) := hA.smul hm1
  haveI : FiniteDimensional k (L k (m • A)) := finiteDimensional_L hX.normal f hX.proj k hc hAm
  haveI : FiniteDimensional k (L k (m • A - Div.ofSet {P})) :=
    Submodule.finiteDimensional_of_le (L_mono (κ := k) (fun y => by
      have := ofSet_nonneg ({P} : Set (CodimOne X)) y
      show (m • A - Div.ofSet {P}) y ≤ (m • A) y
      simp only [Pi.sub_apply]; omega))
  have hT : ∀ y ∈ F.erase P, vanSub (κ := k) (m • A - Div.ofSet {P}) y ≠ ⊤ := fun y hy => by
    obtain ⟨g, hg, hg0, hgy⟩ := h' m (le_trans (le_max_right _ _) hm) y (Finset.ne_of_mem_erase hy)
    exact vanSub_ne_top hc ⟨g, hg⟩ hg0 hgy
  obtain ⟨g, hgU, hgT⟩ := exists_mem_isZariskiOpen_avoid (F.erase P) _ hT hU hUne
  obtain ⟨hg0, G, hGP, hG, hdiv⟩ := hUp g hgU
  refine ⟨G, fun hGF => hgT G (Finset.mem_erase.2 ⟨hGP, hGF⟩) ?_, hGP, hG,
    linEquiv_of_divisorOf hg0 hdiv⟩
  show (g : X.functionField) ∈ L k ((m • A - Div.ofSet {P}) - Div.ofSet {G})
  rw [mem_L k hc]
  refine Or.inr fun y => ?_
  have h1 := congrFun hdiv y
  have h2 := ofSet_pair_apply hGP y
  simp only [Pi.add_apply] at h1 ⊢
  simp only [Pi.sub_apply]
  omega

end KLOS.FreshPair

end
