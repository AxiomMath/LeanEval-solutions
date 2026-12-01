module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.LaplacianCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.AeDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeCuspidal
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeSymmetry

set_option maxSynthPendingDepth 3

/-!
# POS-EQUIV-T: `Mop` commutes with the Hecke operators `T_p`, `p ∤ 2q`

Math: kernel identity `T_p^{(z)} Θ = T_{p²}^{(τ)} Θ` (Niwa 1975, Shintani 1975, Katok–Sarnak 1993 §2; cf.
`ActualAffineThetaPrimeHecke` for the frozen affine version) and self-adjointness of `T_{p²}` on the Weil vector
for `p ∤ 2q`.  The weight-1/2 kernel has level `Γ₀(4N)`, so `p = 2` is excluded here (review note 4, option (b):
`p = 2` is NOT needed: orthogonality for odd `q` uses `POS.Two`, see `BLUEPRINT-POS-2.md`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup
open CompactQuotientL2 TernaryThetaPrincipalDomain HyperbolicQuotient

variable {q : ℕ} [NeZero q]

/-- A continuous cusp-decaying function is integrable on `domain N` (bounded on a finite-measure set). -/
theorem integrableOn_star_of_allCuspDecay (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F)
    (hdec : TernaryThetaDomainPairing.AllCuspDecay F) :
    IntegrableOn (fun z => star (F z)) (domain N) := by
  obtain ⟨B, -, hB⟩ := FiniteTileUniformPairing.domain_bound N F hF hdec (P := Unit)
    (fun _ _ => (1 : ℝ)) Set.univ (fun K _ => ⟨1, zero_le_one, fun _ _ _ _ => le_rfl⟩) 0
    (fun σ => ⟨1, zero_le_one, fun z _ _ _ _ => by simp⟩)
  refine Measure.integrableOn_of_bounded (M := B) (volume_lt_top N).ne
    (hF.star.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (measurableSet_domain N)).mpr (Filter.Eventually.of_forall fun z hz => ?_)
  simpa using hB z hz () trivial

/-- **`Mop` commutes with `T_p`, `p ∤ 2q`, on Hecke eigenvectors of the regular class**
(`T_p f = μ • f`, `f` cuspidal with regular representative `F`): `T_p (Mop b f) = μ • Mop b f`.
From `Mvec_hecke` (EQ-T4), `Mvec_invariant`, `Mop_represents`, `PrimeHeckeL2.operator_ae` /
`OriginalPrimeHecke.representative_operator`, `PrimeHeckeSection.apply_ae_congr`. -/
theorem Mop_hecke_eigen (b : Bool) (p : ℕ) [Fact p.Prime]
    (hpq : p.Coprime (q*q)) (hp2 : p ≠ 2) (μ : ℂ) {g : DomainL2 (q*q)} {F : ℍ → ℂ}
    (hgc : g ∈ CuspidalZeroModeClosed.closedSubmodule (1 : DirichletCharacter ℂ (q*q)))
    (hF : IsRegTest q F) (hev : DeltaEigenAE q F)
    (hgF : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g
      =ᵐ[volume.restrict (domain (q*q))] F)
    (hT : PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) g = μ • g) :
    PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) (Mop b g) = μ • Mop b g := by
  have hgood : ¬ p ∣ 2 * q := by
    intro hd
    rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd with h2 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h2)
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hpq (h2.mul_right q))
  have hFinv : ∀ γ : Gamma0 (q*q), ∀ z, F (γ.val • z) = F z :=
    fun γ z => hF.1.gamma0_inv γ.val γ.property z
  have hHT : Equiv.IsHeckeTest (q*q) F :=
    ⟨hF.2.continuous, fun γ hγ z => hF.1.gamma0_inv γ hγ z, hF.2.decay, hF.2.integrable, hF.2.mean⟩
  have hgF' : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) g =ᵐ[volume] F := ae_eq_of_ae_principal (representative_gamma0_invariant _) hFinv hgF
  have hM : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (Mop b g) =ᵐ[volume] Mvec (q := q) b F :=
    ae_eq_of_ae_principal (representative_gamma0_invariant _) (Mvec_invariant b _)
      (Mop_represents b hgc hF hev hgF)
  have hL : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) (Mop b g)) =ᵐ[volume]
      PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) (Mvec (q := q) b F) :=
    (OriginalPrimeHecke.representative_operator p hpq (1 : DirichletCharacter ℂ (q*q)) (Mop b g)).trans
      (PrimeHeckeSection.apply_ae_congr p (1 : DirichletCharacter ℂ (q*q)) hM)
  have hR1 : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (PrimeHeckeL2.operator p hpq (1 : DirichletCharacter ℂ (q*q)) g) =ᵐ[volume] PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) F :=
    (OriginalPrimeHecke.representative_operator p hpq (1 : DirichletCharacter ℂ (q*q)) g).trans
      (PrimeHeckeSection.apply_ae_congr p (1 : DirichletCharacter ℂ (q*q)) hgF')
  have hAF : PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) F =ᵐ[volume] μ • F := by
    rw [hT] at hR1
    filter_upwards [hR1, CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) μ g, hgF'] with z a1 a2 a3
    rw [← a1, a2]; simp [a3]
  have hC : PrimeHeckeAction.apply p (1 : DirichletCharacter ℂ (q*q)) (Mvec (q := q) b F) = μ • Mvec (q := q) b F := by
    funext z
    rw [← Equiv.Mvec_hecke p q hgood b hHT z, Mvec_congr_ae b hAF, Mvec_smul]
  apply DomainL2_eq_of_ae_principal
  refine ae_restrict_of_ae ?_
  filter_upwards [hL, CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) μ (Mop b g), hM] with z a1 a2 a3
  rw [a1, hC, a2]
  simp [a3]

end DirichletWeylBound.POS
