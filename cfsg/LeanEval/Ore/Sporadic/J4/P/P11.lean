module

public import LeanEval.Ore.Sporadic.J4.P.P11W
public import LeanEval.Ore.Sporadic.J4.P.P11C
public import LeanEval.Ore.Sporadic.J4.P.GenC11
public import LeanEval.Ore.Sporadic.J4.P.GenSylow
public import CFSG.Sporadic.Schreier.J4SEleven

/-!
# J4-P, `p = 11` (class 11B): every `g ∈ C(pJ)` with `pJ ∈ ⟨g⟩` is a commutator
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.EvenSporadicStandard.J4Std.Data11
  CFSG.Sporadic.J4Schreier CertificateChecks.KernelJ4Count

theorem u0J_sq : u0J * u0J = 1 := by
  have hM := j4Facts.mat
  have := eta_xor (elem_uJ hM) (le_refl 11) u0Mask u0Mask
  rw [Nat.xor_self, eta_zero] at this
  exact this.symm

theorem u0J_ne' : u0J ≠ 1 := u0J_ne j4Facts.mat

theorem pJ_u0J : pJ * u0J = u0J * pJ :=
  pJ_comm_u0J j4Facts.mat (maskData_of_chk Certificates.certificate25131)

theorem qJ_pJ : qJ * pJ * qJ⁻¹ = pJ ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]; exact qJ_mul_pJ j4Facts.mat

theorem comm_pJ_u0J : pJ * u0J ∈ commutatorSet J := by
  refine ⟨wordProd xJ w22x, wordProd xJ w22y, ?_⟩
  have h := w22_comm
  rw [commutatorElement_def]
  calc wordProd xJ w22x * wordProd xJ w22y * (wordProd xJ w22x)⁻¹ * (wordProd xJ w22y)⁻¹
      = (pJ * u0J) * (wordProd xJ w22y * wordProd xJ w22x) * (wordProd xJ w22x)⁻¹ *
          (wordProd xJ w22y)⁻¹ := by rw [h]
    _ = pJ * u0J := by group

theorem no_order_121 (g : J) : orderOf g ≠ 11 ^ 2 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine no_order_sq Q11 card_Q11_sylow (fun x hx => ?_) g
  have := Monoid.pow_exponent_eq_one (⟨x, hx⟩ : Q11)
  rw [exponent_Q11] at this
  simpa using congrArg Subtype.val this

theorem card_cent_pJ : Nat.card (Subgroup.centralizer ({pJ} : Set J)) = 242 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hle := card_centralizer_pJ_le
  have h121 : 11 ^ 2 ∣ Nat.card (Subgroup.centralizer ({pJ} : Set J)) :=
    sq_dvd_card_cent Q11 card_Q11_sylow card_Q11 orderOf_pJ
  have hmem : u0J ∈ Subgroup.centralizer ({pJ} : Set J) :=
    Subgroup.mem_centralizer_singleton_iff.2 pJ_u0J.symm
  have hord : orderOf (⟨u0J, hmem⟩ : Subgroup.centralizer ({pJ} : Set J)) = 2 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime (by rw [pow_two]; exact u0J_sq) u0J_ne'
  have h2 : 2 ∣ Nat.card (Subgroup.centralizer ({pJ} : Set J)) := by
    have := orderOf_dvd_natCard (⟨u0J, hmem⟩ : Subgroup.centralizer ({pJ} : Set J))
    rwa [hord] at this
  have hpos : 0 < Nat.card (Subgroup.centralizer ({pJ} : Set J)) := Nat.card_pos
  omega

/-- **J4-P, p = 11 (11B).** -/
theorem J4_P11B : ∀ g ∈ Subgroup.centralizer ({pJ} : Set J), pJ ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < 11 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro g hg htg _
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  exact cent_comm_11 orderOf_pJ card_cent_pJ u0J_sq u0J_ne' pJ_u0J qJ_pJ no_order_121
    comm_pJ_u0J g hg htg

end CFSG.LeanEval.Ore.J4P
