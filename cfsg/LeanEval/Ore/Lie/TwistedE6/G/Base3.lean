module

public import LeanEval.Ore.Lie.TwistedE6.G.Base2
public import CFSG.LieType.Steinberg.TwistedE6.Local

/-!
# ²E₆ base case (I3-base), layer 3: the radicals `Rad j`, `NegRad j` and the two-level statements
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] (θ : k →+* k)

/-- coefficients of the `E₆` roots lying outside the orbit of relative node `j` -/
@[expose] def wOut (j : Fin (Tag.rank .F4)) : Fin (Tag.rank .E6) → ℤ :=
  fun i => if orbitMap i ≠ j then 1 else 0

/-- `cOut j = A⁻¹ · wOut j` -/
@[expose] def cOut : Fin (Tag.rank .F4) → Fin (Tag.rank .E6) → ℚ :=
  ![![7, 9, 13, 18, 13, 7], ![6, 8, 11, 15, 11, 6], ![5, 7, 9, 13, 9, 5], ![6, 9, 12, 17, 12, 6]]

theorem cOut_spec : ∀ (j : Fin (Tag.rank .F4)) (i : Fin (Tag.rank .E6)),
    ∑ l, cOut j l * (((Tag.cartan .E6) l i : ℤ) : ℚ) = (wOut j i : ℚ) := by
  decide +kernel

theorem sum_cOut (a : Fin e6Data.d) :
    ∑ j, gdeg (cOut j) a = 3 * gdeg cHt a := by
  unfold gdeg
  rw [← Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ j, cOut j l = 3 * cHt l := by
    revert l; decide +kernel
  rw [this]; ring

/-- fibre bound: an `E₆` root over a positive relative root other than `α_j` has a coefficient outside node `j` -/
theorem out_pos_fin : ∀ n < (Tag.rootCertificate .E6).roots.length, ∀ j : Fin (Tag.rank .F4),
    0 < ht ((Tag.rootCertificate .E6).root n) → proj ((Tag.rootCertificate .E6).root n) ≠ Pi.single j 1 →
    1 ≤ ∑ i, wOut j i * (Tag.rootCertificate .E6).root n i := by
  decide +kernel

/-- relative root groups over a predicate on relative roots land in `E₆` root groups over the same predicate on projections -/
theorem iSup_twistedRootGroup_le_Q (Q : (Fin (Tag.rank .F4) → ℤ) → Prop) :
    (⨆ β ∈ {β : Fin (Tag.rank .F4) → ℤ | IsRoot .F4 β ∧ Q β}, twistedRootGroup k θ β) ≤
      (⨆ γ ∈ {γ : Fin (Tag.rank .E6) → ℤ | IsRoot .E6 γ ∧ Q (proj γ)},
        e6Data_valid.rootGroup k γ).comap (fixedGroup k θ).subtype := by
  refine iSup₂_le fun β hβ x hx => ?_
  obtain ⟨α, hα, hp⟩ := exists_proj_eq hβ.1
  rw [mem_twistedRootGroup_iff θ hα hp] at hx
  rw [Subgroup.mem_comap, Subgroup.coe_subtype]
  have h1 : Q (proj α) := by rw [hp]; exact hβ.2
  have h2 : Q (proj (TwistedE6.rho α)) := by rw [proj_rho, hp]; exact hβ.2
  exact sup_le (le_iSup₂_of_le (f := fun γ (_ : γ ∈ {γ : Fin (Tag.rank .E6) → ℤ |
      IsRoot .E6 γ ∧ Q (proj γ)}) => e6Data_valid.rootGroup k γ) α ⟨hα, h1⟩ le_rfl)
    (le_iSup₂_of_le (f := fun γ (_ : γ ∈ {γ : Fin (Tag.rank .E6) → ℤ |
      IsRoot .E6 γ ∧ Q (proj γ)}) => e6Data_valid.rootGroup k γ) (TwistedE6.rho α) ⟨isRoot_rho hα, h2⟩
        le_rfl) hx

end CFSG.LeanEval.Ore.TwistedE6Core
