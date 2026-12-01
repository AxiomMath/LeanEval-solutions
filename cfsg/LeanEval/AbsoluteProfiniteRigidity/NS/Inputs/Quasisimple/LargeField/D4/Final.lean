module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.D4.Main
public import CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.Bridge
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel

/-!
# Node `lf-D4-final`: `lie_autCover_D4` (catalogue `D 4 q`, triality)
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.D4

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
  NikolovSegal.Quasisimple.LargeField.AutForm TauCeti

theorem d4_stdCover_univ : ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K], 2 * (2 + 1) < Nat.card K →
    StdCover (Set.univ : Set (adjointGroup Tag.D4 K)) (chevStdDiagram Tag.D4 K)
      (N * ((2 + 2) * 3)) := by
  obtain ⟨N, hN⟩ := ex_decomp Tag.D4
  refine ⟨N, fun K _ _ hK => ?_⟩
  obtain ⟨k, sg, g, hg⟩ := hN K
  have h1 := StdCover.prod (𝒜 := chevStdDiagram Tag.D4 K) (N := N) (L := (2 + 2) * 3)
    (fun j => MulAut.conj (g j) '' Set.range (rootElt Tag.D4 K (sg j) (k j)))
    (fun j => (d4_block_sg K hK (sg j) (k j)).conj (g j))
  refine h1.mono_set ?_
  intro x _
  obtain ⟨u, hu⟩ := hg x
  refine ⟨fun j => g j * rootElt Tag.D4 K (sg j) (k j) (u j) * (g j)⁻¹,
    fun j => ⟨_, ⟨u j, rfl⟩, ?_⟩, hu⟩
  simp [MulAut.conj_apply]

theorem d4_autCover_adjoint : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → AutCover (adjointGroup Tag.D4 K) M := by
  obtain ⟨N, hN⟩ := d4_stdCover_univ
  refine ⟨6, N * ((2 + 2) * 3), fun K _ _ hK => ?_⟩
  exact autCover_of_stdCover (fun β => by
    obtain ⟨γ, hγ, g, hg⟩ := af_D4_std_form K β
    exact ⟨g, γ, hγ, hg⟩) (hN K hK)

theorem d4_bridge (d : ValidLieTypeIndex) (hd : ∃ q, d.1 = .D 4 q) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* adjointGroup Tag.D4 K) := by
  obtain ⟨d, hv⟩ := d
  obtain ⟨q, rfl⟩ := hd
  obtain ⟨K, _, _, hK, -⟩ := CFSG.LieType.SeitzGeneration.exists_field_pow q (m := 1) Nat.one_pos
  rw [pow_one] at hK
  obtain ⟨φ⟩ := CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.nonempty_adjointQuotient_D4_equiv
    (F := K) q hv hK
  have hZ : Subgroup.center ↥(adjointGroup Tag.D4 K) = ⊥ := center_adjointGroup_eq_bot
  refine ⟨K, inferInstance, inferInstance, hK.trans ?_, ⟨φ.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot)⟩⟩
  rw [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_D]

/-- (`lf-D4`) `AutCover` for the catalogue carriers of type `D 4 q` over large fields. -/
theorem lie_autCover_D4 : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    (∃ q, d.1 = .D 4 q) → K₀ < d.fieldOrder → AutCover d.Group M := by
  obtain ⟨K₀, M, h⟩ := d4_autCover_adjoint
  refine ⟨K₀, M, fun d hd hK => ?_⟩
  obtain ⟨K, _, _, hcard, ⟨e⟩⟩ := d4_bridge d hd
  exact AutCover.of_mulEquiv e.symm (h K (hcard ▸ hK))

end NikolovSegal.Quasisimple.LargeField.D4
