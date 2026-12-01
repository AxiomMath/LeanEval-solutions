module

public import LeanEval.RamanujanPetersson.TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

set_option maxSynthPendingDepth 3

/-!
# `℘` of a superlattice as a sum over cosets

If `Λ ⊆ Λ'` are lattices and `S` is a (finite) set of representatives of `Λ' / Λ`, then
`℘_{Λ'}(z) = ∑_{s ∈ S} (℘_Λ(z + s) - ℘_Λ(s))` and `℘'_{Λ'}(z) = ∑_{s ∈ S} ℘'_Λ(z + s)`
(with Mathlib's conventions `℘ = 0`, `℘' = 0` on the lattice, `PeriodPair.weierstrassP_coe`).

Route: directly from the defining series (`PeriodPair.weierstrassP`,
`PeriodPair.derivWeierstrassP`, `PeriodPair.hasSum_weierstrassP`, summability lemmas in
`Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`): `Λ'` is the disjoint union of the
cosets `s + Λ`, so the absolutely summable series over `Λ'` splits into the finite sum over `s` of
the series over `Λ` (`(s, l) ↦ s + l` is a bijection `S × Λ ≃ Λ'`; `HasSum.sigma`/`tsum_prod`,
`Equiv.hasSum_iff`), and `∑_l (1/(z - s - l)² - 1/(s + l)²) = ℘_Λ(z - s) - ℘_Λ(-s)`; finally replace
`S` by `-S` and use evenness (`weierstrassP_neg`, `derivWeierstrassP_neg`). For `z ∈ Λ'` both
sides are handled by the junk-value conventions, or add the hypothesis `z ∉ Λ'`.
-/

@[expose] public noncomputable section

open scoped PeriodPair

namespace PeriodPair

variable {L L' : PeriodPair}

/-- The bijection `S × Λ ≃ Λ'`, `(s, l) ↦ s + l`, given a set of representatives. -/
def repsEquiv (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice) :
    S × L.lattice ≃ L'.lattice :=
  Equiv.ofBijective (fun p => ⟨p.1.1 + p.2.1, add_mem (hS _ p.1.2) (hle p.2.2)⟩) (by
    constructor
    · rintro ⟨⟨s, hs⟩, l, hl⟩ ⟨⟨s', hs'⟩, l', hl'⟩ h
      simp only [Subtype.mk.injEq] at h
      have h1 := (hrep (s + l) (add_mem (hS _ hs) (hle hl))).unique
        ⟨hs, by simpa using hl⟩ ⟨hs', by rw [h]; simpa using hl'⟩
      subst h1
      have : l = l' := by simpa using h
      subst this
      rfl
    · rintro ⟨w, hw⟩
      obtain ⟨s, ⟨hs, hws⟩, -⟩ := hrep w hw
      exact ⟨⟨⟨s, hs⟩, ⟨w - s, hws⟩⟩, by simp⟩)

/-- Splitting a sum over `Λ'` along the cosets of `Λ`. -/
lemma eq_sum_of_hasSum_reps (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {f : ℂ → ℂ} {a : ℂ} {g : ℂ → ℂ} (hf : HasSum (fun w : L'.lattice => f w) a)
    (hg : ∀ s ∈ S, HasSum (fun l : L.lattice => f (s + l)) (g s)) :
    a = ∑ s ∈ S, g s := by
  have h1 := ((repsEquiv hle S hS hrep).hasSum_iff.mpr hf)
  have h2 := h1.prod_fiberwise (g := fun s : S => g s) (fun s => hg s.1 s.2)
  rw [← Finset.sum_coe_sort]
  exact (hasSum_fintype _).unique h2 |>.symm

theorem weierstrassP_eq_sum_of_le (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {z : ℂ} (hz : z ∉ L'.lattice) :
    ℘[L'] z = ∑ s ∈ S, (℘[L] (z + s) - ℘[L] s) := by
  refine eq_sum_of_hasSum_reps hle S hS hrep (f := fun w => 1 / (z + w) ^ 2 - 1 / w ^ 2) ?_ ?_
  · have := (Equiv.neg L'.lattice).hasSum_iff.mpr (L'.hasSum_weierstrassP z)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  · intro s _
    have h1 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP (z + s))
    have h2 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP s)
    convert h1.sub h2 using 1
    all_goals first | rfl | skip
    funext l
    simp only [Function.comp_def, Equiv.neg_apply, NegMemClass.coe_neg, sub_neg_eq_add]
    rw [sub_sub_sub_cancel_right]
    congr 2 <;> ring

theorem derivWeierstrassP_eq_sum_of_le (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {z : ℂ} (hz : z ∉ L'.lattice) :
    ℘'[L'] z = ∑ s ∈ S, ℘'[L] (z + s) := by
  refine eq_sum_of_hasSum_reps hle S hS hrep (f := fun w => -2 / (z + w) ^ 3) ?_ ?_
  · have := (Equiv.neg L'.lattice).hasSum_iff.mpr (L'.hasSum_derivWeierstrassP z)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  · intro s _
    have h1 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_derivWeierstrassP (z + s))
    simpa [Function.comp_def, sub_eq_add_neg, add_assoc] using h1

theorem exists_finset_reps_of_le (hle : L.lattice ≤ L'.lattice) :
    ∃ S : Finset ℂ, (∀ s ∈ S, s ∈ L'.lattice) ∧
      ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice := by
  classical
  set b := L.latticeBasis.ofZLatticeBasis ℝ L.lattice with hb
  have hspan : Submodule.span ℤ (Set.range b) = L.lattice := L.latticeBasis.ofZLatticeBasis_span ℝ
  have hdisc : IsDiscrete (L'.lattice : Set ℂ) := by
    exact isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L'.lattice)
  have hfin : (ZSpan.fundamentalDomain b ∩ (L'.lattice : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed hdisc (ZSpan.fundamentalDomain_isBounded b)
      L'.isClosed_lattice
  refine ⟨hfin.toFinset, fun s hs => (Set.Finite.mem_toFinset hfin).mp hs |>.2, fun w hw => ?_⟩
  have hfl : ∀ x : ℂ, (ZSpan.floor b x : ℂ) ∈ L.lattice := fun x => by
    rw [← hspan]; exact (ZSpan.floor b x).2
  refine ⟨ZSpan.fract b w, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨ZSpan.fract_mem_fundamentalDomain b w, by
      rw [ZSpan.fract_apply]; exact sub_mem hw (hle (hfl w))⟩
  · rw [ZSpan.fract_apply, sub_sub_cancel]; exact hfl w
  · rintro s ⟨hs, hws⟩
    rw [Set.Finite.mem_toFinset] at hs
    have hs' := (ZSpan.fract_eq_self.mpr hs.1).symm
    have : ZSpan.fract b s = ZSpan.fract b w := by
      rw [ZSpan.fract_eq_fract, hspan]
      have : -s + w = w - s := by ring
      rw [this]; exact hws
    exact hs'.trans this

end PeriodPair
