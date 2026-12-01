module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Carrier
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main

/-! # Type A: `PSL_n`, all n (node `pw-lie-a`; see `tasks/pw-lie-a.md`) -/

public section

namespace NikolovSegal.PowerWidth

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag TauCeti

/-- Bridge `d.Group ≃* PSL_{r+1}(K)` for every type-`A` carrier (`r ≥ 1`). -/
theorem bridgeA' (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower) (hd : d.1 = .A r q) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* projectiveSL (r + 1) K) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  refine ⟨GaloisField q.p q.exponent, inferInstance, inferInstance, ?_, ⟨?_⟩⟩
  · rw [GaloisField.card _ _ q.exponent_pos.ne']
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, PrimePower.card_def]
  · exact (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL _ _)

theorem typeA_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => ∃ r q', i = .A r q') := by
  classical
  obtain ⟨m₀, K₀, hSL⟩ := sl_powWidth q hq
  set K₁ := (Finset.range (m₀ + 2)).sup K₀ with hK₁
  refine ⟨32, (fun x : ℕ × PrimePower => LieTypeIndex.A x.1 x.2) ''
    (Set.Iic m₀ ×ˢ {q' | q'.card ≤ K₁}),
    ((Set.finite_Iic m₀).prod (Quasisimple.LieOut.finite_primePower K₁)).image _, ?_⟩
  rintro d ⟨r, q', hd⟩ hdE
  obtain ⟨K, _, _, hcard, ⟨e⟩⟩ := bridgeA' d r q' hd
  letI : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = q'.card := by
    rw [← Nat.card_eq_fintype_card, hcard]
    obtain ⟨d, hv⟩ := d
    simp only at hd
    subst hd
    simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A]
  have hcond : m₀ ≤ r + 1 ∨ ¬ ringChar K ∣ q ∨ K₀ (r + 1) < Fintype.card K := by
    by_cases hr : r ≤ m₀
    · right; right
      rw [hKc]
      by_contra hle
      push Not at hle
      apply hdE
      refine ⟨(r, q'), ⟨hr, ?_⟩, hd.symm⟩
      have : K₀ (r + 1) ≤ K₁ := Finset.le_sup (f := K₀) (by simp; omega)
      show q'.card ≤ K₁
      omega
    · left; omega
  have h1 : PowWidthLE (projectiveSL (r + 1) K) q 32 :=
    PowWidthLE.of_surjective (proj (r + 1) K) (QuotientGroup.mk_surjective) (hSL (r + 1) K hcond)
  exact PowWidthLE.of_mulEquiv e.symm h1

end NikolovSegal.PowerWidth
