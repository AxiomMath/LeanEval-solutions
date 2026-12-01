module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Block
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Bridge

/-!
# Node `lf-TwE-main`: `AutCover` for `²E6(q)`, `³D4(q)` over large fields
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.TwE

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.AutForm

theorem tw_stdCover_univ (t : TwistTag) : ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K]
    (σ : K ≃+* K), (∀ a, 2 * (2 + 1) < Nat.card (TwF t K σ a)) →
      StdCover (Set.univ : Set (TwC t K σ)) (twStd t K σ) (N * (2 + 2)) := by
  obtain ⟨N, hN⟩ := tw_decomp t
  refine ⟨N, fun K _ _ σ hF => ?_⟩
  obtain ⟨a, sg, g, hg⟩ := hN K σ
  have h1 := StdCover.prod (𝒜 := twStd t K σ) (N := N) (L := 2 + 2)
    (fun j => MulAut.conj (g j) '' Set.range (twRoot t K σ (sg j) (a j)))
    (fun j => (tw_block_sg (σ := σ) (sg j) (a j) (hF _)).conj (g j))
  refine h1.mono_set ?_
  intro x _
  obtain ⟨c, hc⟩ := hg x
  refine ⟨fun j => g j * twRoot t K σ (sg j) (a j) (c j) * (g j)⁻¹,
    fun j => ⟨_, ⟨c j, rfl⟩, ?_⟩, hc⟩
  simp [MulAut.conj_apply]

theorem tw_stdForm (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K ≃+* K) {p f : ℕ}
    (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ t.order)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) (β : MulAut (TwC t K σ)) :
    ∃ g : TwC t K σ, ∃ γ ∈ twStd t K σ, β = MulAut.conj g * γ := by
  cases t
  · obtain ⟨γ, ⟨u, δ, rfl⟩, g, hg⟩ := af_twistedE6_std_form hp hf K hK σ hσ β
    exact ⟨g, _, ⟨u, δ, rfl⟩, hg⟩
  · obtain ⟨γ, ⟨δ, rfl⟩, g, hg⟩ := af_triD4_std_form hp hf K hK σ hσ β
    refine ⟨g, _, ⟨1, δ, ?_⟩, hg⟩
    rw [map_one, one_mul]

open TauCeti in
/-- (`lf-TwE`) `AutCover` for the catalogue carriers `²E6(q)`, `³D4(q)` over large fields. -/
theorem lie_autCover_twE : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    ((∃ q, d.1 = .twistedE6 q) ∨ (∃ q, d.1 = .trialityD4 q)) →
      K₀ < d.fieldOrder → AutCover d.Group M := by
  obtain ⟨N6, h6⟩ := tw_stdCover_univ TwistTag.E6
  obtain ⟨N4, h4⟩ := tw_stdCover_univ TwistTag.D4
  refine ⟨6, max N6 N4 * (2 + 2), fun d hd hK => ?_⟩
  obtain ⟨t, K, _, _, σ, hcard, hσ, ⟨e⟩⟩ := tw_bridge d hd
  -- prime power data
  obtain ⟨p, f, hp, hf, hq⟩ : ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ d.fieldOrder = p ^ f := by
    obtain ⟨d0, hv⟩ := d
    rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨q.p, q.exponent, q.prime_p, q.exponent_pos, ?_⟩
      rw [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_twistedE6, PrimePower.card_def]
    · refine ⟨q.p, q.exponent, q.prime_p, q.exponent_pos, ?_⟩
      rw [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_trialityD4, PrimePower.card_def]
  rw [hq] at hcard hσ hK
  have hF : ∀ a, 2 * (2 + 1) < Nat.card (TwF t K σ a) := fun a =>
    lt_of_lt_of_le hK (tw_card_orbitField_ge t K σ _ hcard hσ a)
  have hstd : StdCover (Set.univ : Set (TwC t K σ)) (twStd t K σ) (max N6 N4 * (2 + 2)) := by
    cases t
    · exact (h6 K σ hF).mono_len (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact (h4 K σ hF).mono_len (Nat.mul_le_mul_right _ (le_max_right _ _))
  exact AutCover.of_mulEquiv e.symm
    (autCover_of_stdCover (fun β => tw_stdForm t K σ hp hf hcard hσ β) hstd)

end NikolovSegal.Quasisimple.LargeField.TwE
