module

public import CFSG.Blueprint.NativeSporadic
public import LeanEval.Ore.Sporadic.ThD.Basic
public import CFSG.Sporadic.Th.Certificate
public import CFSG.Sporadic.Th.KernelCentJ
public import CFSG.Sporadic.Th.KernelSimple
public import Certificates.Certificate1021
public import Certificates.Kernel.ThCent.Leaves
public import Certificates.Kernel.ThDemp.OrbAssembly
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Th, Ore: transfer of the corpus centraliser bounds from the matrix model `J` to `Carrier .Th`

The corpus states its bounds for elements of `J` (`thEquivJ : NativeSporadic.Th ≃* J`).  This file sets up
the transfer once (`ThG`, `card_cent_thEquivJ`, `orderOf_thEquivJ`) and proves the per-class representative
lemmas that the corpus covers: `1a`, `5a`, `7a`, `13a`, `31a/b`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel

set_option maxRecDepth 100000

theorem card_thG : Nat.card ThG = 90745943887872000 := card_nativeTh_kernel

theorem finite_thG : Finite ThG := Nat.finite_of_card_ne_zero (by rw [card_thG]; decide)

theorem card_cent_thEquivJ (g : ThG) :
    Nat.card (Subgroup.centralizer ({thEquivJ g} : Set J)) =
      Nat.card (Subgroup.centralizer ({g} : Set ThG)) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv thEquivJ.toEquiv fun x => ?_)).symm
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
  rw [← map_mul, ← map_mul]
  exact thEquivJ.injective.eq_iff.symm

theorem orderOf_thEquivJ (g : ThG) : orderOf (thEquivJ g) = orderOf g := by
  rw [MulEquiv.orderOf_eq]

/-- `1a`: the identity -/
theorem rep_1a_spec : RepSpec 0 1 := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · simp [ord]
  · haveI := finite_thG
    have : Nat.card (Subgroup.centralizer ({(1 : ThG)} : Set ThG)) ≤ Nat.card ThG :=
      Nat.card_le_card_of_injective (Subtype.val : _ → ThG) Subtype.val_injective
    rw [card_thG] at this
    simpa [cc] using this

/-- `2a`: the involution `a` with `C(a) = M` (`2^{1+8}.A9`), order `92897280` -/
theorem rep_2a_spec : RepSpec 1 (thEquivJ.symm a) := by
  refine RepSpec.of_none (by decide) ⟨?_, ?_⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm a)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using CFSG.Sporadic.Th.Kernel.orderOf_a Certificates.th_kernel_facts_ok
  · have h1 := card_cent_thEquivJ (thEquivJ.symm a)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1, centralizer_a_eq_M_kernel, Max3.card_M]; simp [cc]

theorem rep_1a : HasRep 0 := ⟨_, rep_1a_spec⟩

theorem rep_2a : HasRep 1 := ⟨_, rep_2a_spec⟩

/-- `5a` -/
theorem rep_5a : HasRep 7 := by
  obtain ⟨x, hx, hc⟩ := exists_cent5_kernel
  refine ⟨thEquivJ.symm x, RepSpec.of_none (by decide) ⟨?_, ?_⟩⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm x)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using hx
  · have h1 := card_cent_thEquivJ (thEquivJ.symm x)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using hc

/-- `7a` -/
theorem rep_7a : HasRep 11 := by
  obtain ⟨x, hx, hc⟩ := exists_cent7_kernel
  refine ⟨thEquivJ.symm x, RepSpec.of_none (by decide) ⟨?_, ?_⟩⟩
  · have h1 := orderOf_thEquivJ (thEquivJ.symm x)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [ord] using hx
  · have h1 := card_cent_thEquivJ (thEquivJ.symm x)
    rw [MulEquiv.apply_symm_apply] at h1
    rw [← h1]; simpa [cc] using hc

/-- `13a`: every element of order 13 has centraliser of order `≤ 39` (corpus), and one exists (Cauchy) -/
theorem rep_13a : HasRep 22 := by
  haveI := finite_thG
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 13 (by rw [card_thG]; norm_num : 13 ∣ Nat.card ThG)
  refine ⟨g, RepSpec.of_none (by decide) ⟨by simpa [ord] using hg, ?_⟩⟩
  have h1 := CertificateChecks.KernelThCent.card_centralizer_13_le Certificates.th_kernel_facts_ok
    (thEquivJ g) (by rw [orderOf_thEquivJ]; exact hg)
  rw [card_cent_thEquivJ] at h1
  simpa [cc] using h1

/-- `31a`, `31b`: the corpus element `y` of order 31 with `|C(y)| ≤ 31`, and its inverse -/
theorem rep_31 : HasRep 41 ∧ HasRep 42 := by
  obtain ⟨-, ⟨x, -, hx, hc⟩⟩ := CertificateChecks.KernelThDemp.th_centralizer_bounds
    (Kernel.card_J_eq Certificates.th_kernel_facts_ok).le
  have h1 := orderOf_thEquivJ (thEquivJ.symm x)
  have h2 := card_cent_thEquivJ (thEquivJ.symm x)
  rw [MulEquiv.apply_symm_apply] at h1 h2
  refine ⟨⟨thEquivJ.symm x, RepSpec.of_none (by decide) ⟨?_, ?_⟩⟩,
    ⟨(thEquivJ.symm x)⁻¹, RepSpec.of_none (by decide) ⟨?_, ?_⟩⟩⟩
  · rw [← h1]; simpa [ord] using hx
  · rw [← h2]; simpa [cc] using hc
  · rw [orderOf_inv, ← h1]; simpa [ord] using hx
  · rw [card_centralizer_inv, ← h2]; simpa [cc] using hc

end CFSG.LeanEval.Ore.ThD
