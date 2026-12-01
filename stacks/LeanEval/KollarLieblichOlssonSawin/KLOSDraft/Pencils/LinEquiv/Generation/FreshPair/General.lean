module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ResidualOff
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.MemberScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ExactVanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Translate
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Avoid
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple

set_option maxSynthPendingDepth 3

/-!
# Bertini input for 6.5.9*: general members of `|nA|` and of `|nA - P|` (Weil-divisor level)

Let `X` be a normal projective variety over `k` (char `0`, `k` algebraically closed in `K(X)`) of
dimension `≥ 2`, `A` an ample divisor (`IsBasisAmple`), `κ = k` the constant field and
`L k D ⊆ K(X)` the space of sections of `𝒪(D)`.  This file states, as proved lemmas, the two
facts that the book takes from Bertini (10.1.15, 10.1.16):

* `exists_open_member` (book 10.1.16 with `W = ∅`, `Z = X`): for `n ≫ 0` a general section of
  `𝒪(nA)` has divisor `H`, a geometrically integral prime divisor.
* `exists_open_residual` (10.1.16 with `W = P`, `Z = X`, items (1), (2), (4)): for `n ≫ 0` a general
  section of `𝒪(nA - P)` has divisor `G ≠ P`, geometrically integral, with `div g + nA = P + G`.

"General" means: the section lies in a nonempty Zariski-open subset of the (finite-dimensional)
space of sections.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **Bertini for `|nA|`.** -/
theorem exists_open_member [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {A : Div X} (hA : IsBasisAmple X A) :
    letI := functionFieldAlgebra f
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ U : Set (L k (n • A)),
      IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ g ∈ U, (g : X.functionField) ≠ 0 ∧
        ∃ H : CodimOne X, IsGeomIntegralDiv f H ∧
          divisorOf (g : X.functionField) + n • A = Div.ofSet {H} := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  obtain ⟨n₀, hn₀, h⟩ := bertini_member_scheme' hX d hd1 hdX hA
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  have hAn : IsBasisAmple X (n • A) := hA.smul (le_trans hn₀ hn)
  obtain ⟨Mo, U, hU, hne, hUp⟩ := h n hn
  exact ⟨U, hU, hne, fun g hg => ⟨(hUp g hg).1,
    member_of_geomIntegral hX hAn Mo g (hUp g hg).1 (hUp g hg).2⟩⟩

/-- **Bertini for `|nA - P|`.** -/
theorem exists_open_residual [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {A : Div X} (hA : IsBasisAmple X A)
    (P : CodimOne X) :
    letI := functionFieldAlgebra f
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ U : Set (L k (n • A - Div.ofSet {P})),
      IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ g ∈ U, (g : X.functionField) ≠ 0 ∧
        ∃ G : CodimOne X, G ≠ P ∧ IsGeomIntegralDiv f G ∧
          divisorOf (g : X.functionField) + n • A = Div.ofSet {P, G} := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨n₁, hn₁, h₁⟩ := bertini_residual_off hX d hd1 hdX hA P
  obtain ⟨n₂, hn₂, h₂⟩ := exists_exact_vanishing' hX hA P
  refine ⟨max n₁ n₂, le_trans hn₁ (le_max_left _ _), fun n hn => ?_⟩
  obtain ⟨U, hU, hne, hUp⟩ := h₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨g₀, hg₀, hg₀0, hg₀P⟩ := h₂ n (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := le_trans hn₁ (le_trans (le_max_left _ _) hn)
  have hAn : IsBasisAmple X (n • A) := hA.smul hn1
  haveI : FiniteDimensional k (L k (n • A)) := finiteDimensional_L hX.normal f hX.proj k hc hAn
  haveI : FiniteDimensional k (L k (n • A - Div.ofSet {P})) :=
    Submodule.finiteDimensional_of_le (L_mono (κ := k) (fun y => by
      have := ofSet_nonneg ({P} : Set (CodimOne X)) y
      show (n • A - Div.ofSet {P}) y ≤ (n • A) y
      simp only [Pi.sub_apply]; omega))
  let V₂ : Submodule k (L k (n • A - Div.ofSet {P})) :=
    (L k (n • A - Div.ofSet {P} - Div.ofSet {P})).comap (L k (n • A - Div.ofSet {P})).subtype
  have hV₂ : V₂ ≠ ⊤ := by
    intro htop
    have hmem : (⟨g₀, hg₀⟩ : L k (n • A - Div.ofSet {P})) ∈ V₂ := by rw [htop]; trivial
    rcases (mem_L k hc).1 hmem with h | h
    · exact hg₀0 h
    · have h1 : 0 ≤ divisorOf g₀ P + ((n • A) P - Div.ofSet ({P} : Set (CodimOne X)) P -
          Div.ofSet ({P} : Set (CodimOne X)) P) := h P
      have h2 : Div.ofSet ({P} : Set (CodimOne X)) P = 1 := by simp [Div.ofSet]
      have h3 : (divisorOf g₀ + n • A) P = 1 := hg₀P
      have h4 : (divisorOf g₀ + n • A) P = divisorOf g₀ P + (n • A) P := rfl
      omega
  obtain ⟨g, hgU, hgV⟩ := KLOS.exists_mem_not_mem_of_isZariskiOpen hU hne hV₂
  refine ⟨U ∩ (V₂ : Set _)ᶜ, KLOS.IsZariskiOpen.inter' hU (isZariskiOpen_compl_submodule _),
    ⟨g, hgU, hgV⟩, fun g' hg' => ?_⟩
  obtain ⟨hg0, G, hGP, hG, hrest⟩ := hUp g' hg'.1
  refine ⟨hg0, G, hGP, hG, ?_⟩
  have hgm : (g' : X.functionField) ∈ L k (n • A - Div.ofSet {P}) := g'.2
  have heff := ((mem_L k hc).1 hgm).resolve_left hg0
  have hnotV₂ : ¬ ((g' : X.functionField) = 0 ∨
      Div.IsEffective (divisorOf (g' : X.functionField) + (n • A - Div.ofSet {P} - Div.ofSet {P}))) := by
    intro h
    exact hg'.2 (by
      show (g' : L k (n • A - Div.ofSet {P})) ∈ V₂
      exact (mem_L k hc).2 h)
  have hDP : (divisorOf (g' : X.functionField) + n • A) P = 1 := by
    by_contra hne1
    apply hnotV₂
    right
    intro y
    have h1 := heff y
    simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
    by_cases hyP : y = P
    · subst hyP
      have h2 : Div.ofSet ({y} : Set (CodimOne X)) y = 1 := by simp [Div.ofSet]
      have h3 : (divisorOf (g' : X.functionField) + n • A) y ≠ 1 := hne1
      simp only [Pi.add_apply] at h3
      omega
    · have h2 : Div.ofSet ({P} : Set (CodimOne X)) y = 0 := by simp [Div.ofSet, hyP]
      omega
  funext y
  by_cases hyP : y = P
  · subst hyP
    rw [hDP]
    simp [Div.ofSet]
  · rw [hrest y hyP, ofSet_pair_apply hGP y]
    have h2 : Div.ofSet ({P} : Set (CodimOne X)) y = 0 := by simp [Div.ofSet, hyP]
    rw [h2, zero_add]

end KLOS.FreshPair

end
