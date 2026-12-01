module

public import LeanEval.Ore.Lie.Tits.CertGlueS
public import LeanEval.Ore.Lie.Tits.CertNFinal
public import LeanEval.Ore.Lie.Tits.CertHFinal
public import CFSG.RankThree.PartOne.KE.TitsFiveCentralizer
public import CFSG.Sporadic.Schreier.TitsDAction
public import Certificates.Kernel.SporSch.Tits.Five10050

/-!
# Tits group: glue for the centralizers

Proves `cert_Ct_proof` and `cert_C5_proof`: every element of the centralizer in `titsD` of
`titsTD`, respectively of `fiveD` (the image of `titsFive`), is a commutator in `titsD`, from the
chain certificates `Tits.CertNFinal`, `Tits.CertHFinal` and `Tits.CertSFinal`.
-/

public noncomputable section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Tits

open CFSG.Sporadic.Schreier.Tits CFSG.RankThree.PartOne.KE
open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.KS.Raw
open CFSG.LeanEval.Ore.Tits.Kern

/-- `titsFive` as an element of `titsD`. -/
@[expose] def fiveD : titsD := ⟨titsFive, titsH_le_titsD titsFive_mem_titsH⟩

theorem mem_stab_iff' {g : titsD} : g ∈ titsPointStab ↔ (g : Equiv.Perm (Fin 1755)) 0 = 0 := by
  rw [titsPointStab_eq_stabilizer]
  exact Iff.rfl

theorem cert_Ct_proof : ∀ g : titsD, g ∈ Subgroup.centralizer ({titsTD} : Set titsD) →
    g ∈ commutatorSet titsD := by
  intro g hg
  have hcomm : (g : Equiv.Perm (Fin 1755)) * titsTInv = titsTInv * g := by
    have := Subgroup.mem_centralizer_singleton_iff.1 hg
    simpa [titsTD] using congrArg Subtype.val this
  have hCt : (g : Equiv.Perm (Fin 1755)) ∈ titsCt := by
    rw [titsD_centralizer_t.1]
    exact Subgroup.mem_inf.2 ⟨g.2, Subgroup.mem_centralizer_singleton_iff.2 hcomm⟩
  have hN : (g : Equiv.Perm (Fin 1755)) ∈ titsN := (Subgroup.mem_inf.1 hCt).1
  have hQ : (g : Equiv.Perm (Fin 1755)) ∈ titsQN.originalSubgroup := by
    rw [titsQN_facts.2.2.1]; exact hN
  have hτ : Rep 1755 (unpack 1755 11 CertificateChecks.KernelSporSch.TitsT) titsTInv :=
    CertificateChecks.KernelSporSch.TitsInv.t_eq ▸ titsTInv_rep
  have hL : all5 1755 titsNLevels (predP (fun σ => σ * titsTInv = titsTInv * σ →
      ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹)) = true := CertN.leaves_N titsTInv hτ
  obtain ⟨a, ha, hp⟩ := all5_spec titsN_chainArrays (by norm_num : 0 < 4)
    titsLocalChains_check.2.2.1
    (by show (finList 1755 titsNBase).length = 5; simp [finList, titsCentral_check.2.2.1])
    hL hQ
  exact mem_commSet_of_perm (predP_spec _ hp ha hcomm)

theorem cert_C5_proof : ∀ g : titsD, g ∈ Subgroup.centralizer ({fiveD} : Set titsD) →
    (g : Equiv.Perm (Fin 1755)) 0 = 0 → g ∈ commutatorSet titsD := by
  intro g hg h0
  have hcomm : (g : Equiv.Perm (Fin 1755)) * titsFive = titsFive * g := by
    have := Subgroup.mem_centralizer_singleton_iff.1 hg
    simpa [fiveD] using congrArg Subtype.val this
  have hH : (g : Equiv.Perm (Fin 1755)) ∈ titsH := by
    rw [titsH_eq_stab]
    exact Subgroup.mem_map.2 ⟨g, mem_stab_iff'.2 h0, rfl⟩
  have hQ : (g : Equiv.Perm (Fin 1755)) ∈ titsQH.originalSubgroup := by
    rw [titsQH_facts.2.2.1]; exact hH
  have hτ : Rep 1755 (unpack 1755 11 CertificateChecks.KernelSporSch.TitsF) titsFive :=
    CertificateChecks.KernelSporSch.TitsFive.f_eq ▸ titsFive_rep
  have hL : all5 1755 titsHLevels (predP (fun σ => σ * titsFive = titsFive * σ →
      ∃ x ∈ titsD, ∃ y ∈ titsD, σ = x * y * x⁻¹ * y⁻¹)) = true := CertH.leaves_H titsFive hτ
  obtain ⟨a, ha, hp⟩ := all5_spec titsH_chainArrays (by norm_num : 0 < 4)
    titsLocalChains_check.1
    (by show (finList 1755 titsHBase).length = 5; simp [finList, titsCentral_check.2.1])
    hL hQ
  exact mem_commSet_of_perm (predP_spec _ hp ha hcomm)

end CFSG.LeanEval.Ore.Tits
