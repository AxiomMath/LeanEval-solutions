module

public import LeanEval.Ore.Lie.Tits.CertSFinal
public import LeanEval.Ore.Lie.Tits.KernB

/-!
# Tits group: glue for the subgroup `titsSylow`

From the chain certificate `Tits.CertSFinal` and the packed predicate of `Tits.KernB`,
`cert_two_proof`: every element of `titsSylow` is a commutator in `titsD`.
-/

public noncomputable section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits

open CFSG.Sporadic.Schreier.Tits CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
open CFSG.LeanEval.Ore.Tits.Kern

theorem mem_commSet_of_perm {g : titsD}
    (h : ∃ x ∈ titsD, ∃ y ∈ titsD, (g : Equiv.Perm (Fin 1755)) = x * y * x⁻¹ * y⁻¹) :
    g ∈ commutatorSet titsD := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine mem_commutatorSet_iff.2 ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simpa [commutatorElement_def] using hxy.symm

open Classical in
theorem cert_two_proof : ∀ g ∈ (titsSylow : Subgroup titsD), g ∈ commutatorSet titsD := by
  intro g hg
  have hS : (g : Equiv.Perm (Fin 1755)) ∈ titsS := by
    rw [coe_titsSylow] at hg
    exact hg
  have hsQ : (g : Equiv.Perm (Fin 1755)) ∈ titsQS.originalSubgroup := by
    rw [titsQS_facts.2.2.1]; exact hS
  have hL : all5 1755 titsSLevels
      (predP (fun σ => ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹)) = true :=
    CertS.leaves_S
  obtain ⟨a, ha, hp⟩ := all5_spec titsS_chainArrays (by norm_num : 0 < 4)
    titsLocalChains_check.2.1
    (by show (finList 1755 titsSBase).length = 5; simp [finList, titsCentral_check.1])
    hL hsQ
  exact mem_commSet_of_perm (predP_spec _ hp ha)

end CFSG.LeanEval.Ore.Tits
