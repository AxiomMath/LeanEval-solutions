module

public import LeanEval.Ore.Lie.F4.GaussCell
public import LeanEval.Ore.Lie.ExcResidue.GaussTwoCell
public import LeanEval.Ore.Lie.F4.GaussGeneric
public import LeanEval.Ore.Lie.F4.AdjointQuot
public import CFSG.LieType.Chevalley.RootDiagonalWeylTransporter
public import CFSG.LieType.Chevalley.RootCharacterConjugation

/-!
# Gauss decomposition over `𝔽_2` and the general-`q` Step-1 form (exceptional residue, T2-1/T4-2)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell CFSG.LieType.Chevalley
  CFSG.LeanEval.Ore.Chev CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- **T4-2.** Step 1 only: a non-central element has a conjugate `v * t * u`, `v ∈ U⁻`,
`t ∈ T`, `u ∈ U⁺`. -/
theorem gauss_step1_vtu [Finite K] (g : adjointGroup τ K)
    (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ t ∈ torusGroup τ K,
      ∃ u ∈ posUnipotent τ K, ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * t * u := by
  obtain ⟨k, hk⟩ := exists_conj_bigCellDet_ne_all K g hg
  obtain ⟨v, hv, t, ht, u, hu, e⟩ := exists_vtu_eq (k * g * k⁻¹).2 hk
  exact ⟨k, v, hv, t, ht, u, hu, e⟩

/-- **T2-1.** Over `𝔽_2` the torus is trivial, so Step 1 gives `v * u`. -/
theorem gauss_two [Finite K] (hK : Nat.card K = 2) (g : adjointGroup τ K)
    (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ u ∈ posUnipotent τ K,
      ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * u := by
  obtain ⟨k, v, hv, t, ht, u, hu, e⟩ := gauss_step1_vtu g hg
  have hsub : Subsingleton Kˣ := by
    classical
    haveI : Fintype K := Fintype.ofFinite K
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_units]
    rw [Nat.card_eq_fintype_card] at hK
    omega
  obtain ⟨b, rfl⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup ht
  have hb : b = fun _ => 1 := funext fun _ => Subsingleton.elim _ _
  have h1 : rootDiagUnit τ b = 1 := by
    rw [hb]
    exact rootDiagUnit_one
  refine ⟨k, v, hv, u, hu, ?_⟩
  rw [e, h1, mul_one]

end CFSG.LeanEval.Ore.ExcResidue
