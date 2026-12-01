module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalModulusFloor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RealPoissonPrefix
open HOctantPoisson

lemma frequency_box_floor {R : ℝ}(hR : 0≤R) :
    FrequencyLatticeTail.box R=FrequencyLatticeTail.box (⌊R⌋₊:ℝ) := by
  simp only [FrequencyLatticeTail.box,Int.floor_natCast,Int.natCast_floor_eq_floor hR]

lemma mem_moduli {q r : ℕ}[NeZero q]{Q L : ℝ}(hQ : 0≤Q) :
    r∈DyadicTailModuli.moduli q Q L ↔
      Nat.succPNat r∈PositiveFourReindex.initial ⌊Q^L/(q:ℝ)⌋₊ := by
  rw [NaturalModulusFloor.mem_moduli hQ,PositiveFourReindex.mem_initial]
  rfl

lemma sum_moduli {q : ℕ}[NeZero q]{Q L : ℝ}(hQ : 0≤Q)(f : ℕ+→ℂ) :
    (∑r∈DyadicTailModuli.moduli q Q L,f (Nat.succPNat r))=
      ∑r∈PositiveFourReindex.initial ⌊Q^L/(q:ℝ)⌋₊,f r := by
  classical
  apply Finset.sum_bij (fun r _=>Nat.succPNat r)
  · intro r hr
    exact (mem_moduli hQ).mp hr
  · intro r hr s hs he
    exact Nat.succPNat_injective he
  · intro r hr
    refine ⟨r.natPred,?_,PNat.succPNat_natPred r⟩
    apply (mem_moduli hQ).mpr
    simpa only [PNat.succPNat_natPred] using hr
  · intro r hr
    rfl

/-- Exact original real-cutoff moduli/frequency sum, now identified with positive integer prefixes. -/
lemma actual_sum {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale){Q L K : ℝ}(hQ : 0≤Q) :
    (∑r∈DyadicTailModuli.moduli q Q L,∑m∈FrequencyLatticeTail.box (Q^K),
      AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ d n b m)=
      AdmissibleShortHDecomposition.finite χ b T Δ d n ⌊Q^L/(q:ℝ)⌋₊ ⌊Q^K⌋₊ := by
  rw [frequency_box_floor (Real.rpow_nonneg hQ K)]
  change (∑r∈DyadicTailModuli.moduli q Q L,∑m∈FrequencyLatticeTail.box (⌊Q^K⌋₊:ℝ),
    AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b (Nat.succPNat r) m)=_
  exact sum_moduli (q:=q) (L:=L) hQ (fun r=>
    ∑m∈FrequencyLatticeTail.box (⌊Q^K⌋₊:ℝ),
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r m)

end DirichletWeylBound.RealPoissonPrefix
