module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sweep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDiv

set_option maxSynthPendingDepth 3

/-!
# Sums of general sections (KLOS 4.2.2)

For `D'` very ample, general `m`-tuples `v` of sections of `L(D')` consist of geometrically reduced,
pairwise good sections; then `∏ vᵢ ∈ L(m D')` is geometrically reduced (distinct components, `Z`
is `S₁`), hence in the sweep of the good lines of `m D'`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem ord_div' {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) (z : X) :
    X.ord (f / g) z = X.ord f z - X.ord g z := by
  rw [div_eq_mul_inv, Scheme.ord_mul hf (inv_ne_zero hg), ord_inv hg]
  ring

/-- In characteristic `0` on a normal `X`: a nonzero section is a geometrically reduced member iff
the divisor `div f + E` has all coefficients `≤ 1` (Cartier divisors on normal schemes are `S₁`;
`R₀` is the coefficient condition; reduced = geometrically reduced in char `0`). -/
theorem SheafModel.isReducedMember_iff [CharZero κ] (hnorm : IsNormalScheme X)
    (hc : IsConstantField X κ) (hE : IsBasisAmple X E) (Mo : SheafModel S E) (f : L κ E) :
    Mo.IsReducedMember f ↔ f ≠ 0 ∧ ∀ y, divisorOf (f : X.functionField) y + E y ≤ 1 := by
  haveI := isNormal_of_isNormalScheme hnorm
  rw [SheafModel.isReducedMember_iff_charts hc hE Mo f]
  refine and_congr_right fun hf0 => ?_
  have hf' : (f : X.functionField) ≠ 0 := fun h => hf0 (Subtype.ext h)
  constructor
  · intro H y
    obtain ⟨U, hU, hyU, g, hg⟩ := exists_chart_of_isBasisAmple hE y.1
    haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
    obtain ⟨a, ha⟩ := hg.exists_section hc f
    have ha0 : a ≠ 0 := fun h => by
      rw [h, map_zero] at ha
      exact div_ne_zero hf' hg.1 ha.symm
    have h1 := (reduced_quotient_iff hU ha0).1 (H U hU g hg a ha) y hyU
    rw [ha, ord_div' hf' hg.1] at h1
    have h2 := hg.2 y hyU
    simp only [divisorOf]
    omega
  · intro H U hU _ g hg a ha
    have ha0 : a ≠ 0 := fun h => by
      rw [h, map_zero] at ha
      exact div_ne_zero hf' hg.1 ha.symm
    refine (reduced_quotient_iff hU ha0).2 fun Z hZ => ?_
    rw [ha, ord_div' hf' hg.1]
    have h2 := hg.2 Z hZ
    have := H Z
    simp only [divisorOf] at this
    omega

theorem withBot_arith {t d : WithBot ℕ∞} (h0 : t ≠ ⊥) (hd : d ≠ ⊤) (h1 : t + 1 = d)
    (h2 : t + 2 ≤ d) : False := by
  induction t using WithBot.recBotCoe with
  | bot => exact h0 rfl
  | coe t =>
    induction t using ENat.recTopCoe with
    | top =>
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by norm_cast
      exact hd (by rw [← h1, this]; rfl)
    | coe n =>
      rw [← h1] at h2
      have : ((n : ℕ∞) : WithBot ℕ∞) + 2 = (((n + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by norm_cast
      have h3 : ((n : ℕ∞) : WithBot ℕ∞) + 1 = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by norm_cast
      rw [this, h3] at h2
      norm_cast at h2
      omega

/-- A good pair has no common component. -/
theorem SheafModel.IsGoodPair.not_common [CharZero κ] (hnorm : IsNormalScheme X)
    (Mo : SheafModel S E) {f g : L κ E} (h : Mo.IsGoodPair f g) (y : CodimOne X) :
    ¬ (0 < divisorOf (f : X.functionField) y + E y ∧ 0 < divisorOf (g : X.functionField) y + E y) := by
  rintro ⟨hf, hg⟩
  have hfi := h.1
  have hf0 : f ≠ 0 := by
    intro h0
    have := hfi.ne_zero 0
    simp [h0] at this
  have hg0 : g ≠ 0 := by
    intro h0
    have := hfi.ne_zero 1
    simp [h0] at this
  have hsub : ∀ (k : L κ E), k ≠ 0 → 0 < divisorOf (k : X.functionField) y + E y →
      closure {y.1} ⊆ ((zeroScheme X Mo.M (Mo.e k)).support : Set X) := by
    intro k hk hpos
    have hyk : y.1 ∈ ((zeroScheme X Mo.M (Mo.e k)).support : Set X) := by
      have : y.1 ∈ (divisorOf (k : X.functionField) + E).supp := by
        refine Set.mem_iUnion₂.2 ⟨y, ?_, subset_closure rfl⟩
        simp only [Function.mem_support]
        simp only [Pi.add_apply]
        omega
      rw [← Mo.support_eq k hk] at this
      exact this
    exact closure_minimal (Set.singleton_subset_iff.2 hyk) (zeroScheme X Mo.M (Mo.e k)).support.isClosed
  have hT : closure {y.1} ⊆ Mo.baseSupport f g := fun x hx => ⟨hsub f hf0 hf hx, hsub g hg0 hg hx⟩
  have h2 := h.dim_le Mo isClosed_closure isIrreducible_singleton.closure hT
  have h1 := dim_closure_codimOne S y
  have hne : (closure {y.1} : Set X).Nonempty := ⟨y.1, subset_closure rfl⟩
  have h0 : topologicalKrullDim (closure {y.1} : Set X) ≠ ⊥ := by
    rw [Ne, topologicalKrullDim_eq_bot_iff_isEmpty]
    exact fun hh => hh.false ⟨y.1, subset_closure rfl⟩
  have hd : topologicalKrullDim X ≠ ⊤ :=
    (topologicalKrullDim_lt_top_of_isProjectiveHom S.g S.isProjective).ne
  exact withBot_arith h0 hd h1 h2

theorem ord_prod {m : ℕ} (v : Fin m → X.functionField) (hv : ∀ i, v i ≠ 0) (x : X) :
    X.ord (∏ i, v i) x = ∑ i, X.ord (v i) x := by
  classical
  have : ∀ t : Finset (Fin m), (∏ i ∈ t, v i) ≠ 0 ∧
      X.ord (∏ i ∈ t, v i) x = ∑ i ∈ t, X.ord (v i) x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨by simp, by simpa using ord_one x⟩
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨mul_ne_zero (hv a) ih.1, ?_⟩
      rw [Scheme.ord_mul (hv a) ih.1, ih.2]
  exact (this Finset.univ).2

/-- Divisor-level: a product of reduced, pairwise-component-free sections is reduced. -/
theorem SheafModel.isReducedMember_prod [CharZero κ] (hnorm : IsNormalScheme X)
    (hc : IsConstantField X κ) {m : ℕ} (hE1 : IsBasisAmple X (1 • E)) (hEm : IsBasisAmple X (m • E))
    (hm : 1 ≤ m) (Mom : SheafModel S (m • E)) (Mo1 : SheafModel S (1 • E))
    (v : Fin m → L κ (1 • E))
    (hred : ∀ i, Mo1.IsReducedMember (v i))
    (hgood : ∀ i j, i ≠ j → Mo1.IsGoodPair (v i) (v j)) :
    Mom.IsReducedMember ⟨∏ i, (v i : X.functionField), prod_mem_L' κ _ fun i => (v i).2⟩ := by
  classical
  have hv0 : ∀ i, (v i : X.functionField) ≠ 0 := fun i h =>
    (hred i).1 (Subtype.ext h)
  rw [SheafModel.isReducedMember_iff hnorm hc hEm]
  refine ⟨fun h => ?_, fun y => ?_⟩
  · have : (∏ i, (v i : X.functionField)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hv0 i
    exact this (congrArg Subtype.val h)
  · show X.ord (∏ i, (v i : X.functionField)) y.1 + (m • E) y ≤ 1
    rw [ord_prod _ hv0]
    set a : Fin m → ℤ := fun i => divisorOf (v i : X.functionField) y + (1 • E) y with ha
    have hsum : ∑ i, X.ord (v i : X.functionField) y.1 + (m • E) y = ∑ i, a i := by
      simp only [ha, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, divisorOf, one_smul]
      simp
    rw [hsum]
    have h0 : ∀ i, 0 ≤ a i := fun i => by
      haveI := isNormal_of_isNormalScheme hnorm
      have hmem : (v i : X.functionField) = 0 ∨
          Div.IsEffective (divisorOf (v i : X.functionField) + 1 • E) := (mem_L κ hc).1 (v i).2
      exact (hmem.resolve_left (hv0 i)) y
    have h1 : ∀ i, a i ≤ 1 := fun i => by
      have := ((SheafModel.isReducedMember_iff hnorm hc hE1 Mo1 (v i)).1 (hred i)).2 y
      simpa [ha] using this
    have h2 : ∀ i j, i ≠ j → a i ≤ 0 ∨ a j ≤ 0 := fun i j hij => by
      have := (hgood i j hij).not_common hnorm Mo1 y
      by_contra hc
      push Not at hc
      exact this hc
    by_cases hex : ∃ j, 0 < a j
    · obtain ⟨j, hj⟩ := hex
      rw [Finset.sum_eq_single j]
      · exact h1 j
      · intro i _ hij
        have := h2 i j hij
        have := h0 i
        omega
      · simp
    · push Not at hex
      have : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hex i) (h0 i)
      omega

end KLOS

end
