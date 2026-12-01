module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Final
public import CFSG.Adapters.TauCetiLieModels
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic

/-!
# Catalogue groups of type `B_r` (`q` odd), `D_r`, `²D_r`: `AutCover` of the group itself
(node `om_lf_cat`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open TauCeti CFSG.Open Matrix NikolovSegal.Quasisimple.Width.Om

universe u

theorem o_two_ne_zero_of_card (q : PrimePower) (hp : q.p ≠ 2) (K : Type) [Field K] [CharP K q.p] :
    (2 : K) ≠ 0 := by
  intro h0
  have : q.p ∣ 2 := (CharP.cast_eq_zero_iff K q.p 2).1 (by exact_mod_cast h0)
  have h2 : q.p ≤ 2 := Nat.le_of_dvd (by norm_num) this
  have := q.prime_p.two_le
  omega

/-- `B_r(q)`, `q` odd, `r ≥ 3`. -/
theorem o_cat_B : ∃ K₀ L : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .B r q → q.p ≠ 2 → 3 ≤ r → K₀ < d.fieldOrder → AutCover d.Group L := by
  obtain ⟨K₀, L, h⟩ := o_pOmegaOdd_autCover
  refine ⟨K₀, L, fun d r q hd hp hr hK => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card q.p q.exponent q.exponent_pos.ne'
  have hfo := obr_fieldOrder_B r q hv
  have e := (obr_B_equiv r q hv hp hr (GaloisField q.p q.exponent) hcard).trans
    (obr_oddUnif r (GaloisField q.p q.exponent))
  refine AutCover.of_mulEquiv e.symm (h r hr _ ?_ (o_two_ne_zero_of_card q hp _))
  rw [hcard, ← hfo]; exact hK

/-- `D_r(q)`, `r ≥ 5`. -/
theorem o_cat_D : ∃ K₀ L : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .D r q → 5 ≤ r → K₀ < d.fieldOrder → AutCover d.Group L := by
  obtain ⟨K₀, L, h⟩ := o_pOmegaPlus_autCover
  refine ⟨K₀, L, fun d r q hd hr hK => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card q.p q.exponent q.exponent_pos.ne'
  have hfo := obr_fieldOrder_D r q hv
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have e := (obr_D_equiv (m + 1) q hv (GaloisField q.p q.exponent) hcard).trans
    (obr_plusUnif m (GaloisField q.p q.exponent))
  refine AutCover.of_mulEquiv e.symm (h m (by omega) _ ?_)
  rw [hcard, ← hfo]; exact hK

/-- `²D_r(q)`, `r ≥ 4`. -/
theorem o_cat_twD : ∃ K₀ L : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .twistedD r q → 4 ≤ r → K₀ < d.fieldOrder → AutCover d.Group L := by
  obtain ⟨K₀, L, h⟩ := o_pOmegaMinus_autCover
  refine ⟨K₀, L, fun d r q hd hr hK => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hm := CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _)
  rcases hm.2 with ⟨-, K, _, _, hKc, b, c, hirr, ⟨e⟩⟩ | ⟨h0, -⟩
  · have hfo := obr_fieldOrder_twistedD r q hv
    refine AutCover.of_mulEquiv (e.trans (obr_minusUnif r K b c)).symm (h r hr K ?_ b c hirr)
    rw [hKc, ← hfo]; exact hK
  · omega

end NikolovSegal.Quasisimple.LargeField.O
