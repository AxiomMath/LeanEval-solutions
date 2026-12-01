module

public import LeanEval.FiveTransitive.Lie2AGeomY

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] [Finite K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- `|E| ≥ q^(2(n-2)) · q` where `q = |Fix σ|` (so `|E| = Q^(2n-3)`). -/
theorem card_Eg_ge (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {v0 : Fin n → K} (hv0 : herm σ e v0 = 1) {Y : Submodule K (Fin n → K)}
    (hYp : Y ≤ perp σ e) (hYe : Y ⊓ Submodule.span K {e} = ⊥)
    (hYd : Module.finrank K Y + 2 = n) :
    fixCard σ ^ (2 * (n - 2)) * fixCard σ ≤ Nat.card (Eg σ e) := by
  classical
  have hY : Nat.card Y = fixCard σ ^ (2 * (n - 2)) := by
    rw [Module.natCard_eq_pow_finrank (K := K), card_eq_fixCard_sq hσ,
      show Module.finrank K Y = n - 2 by omega, ← sq, ← pow_mul, mul_comm]
  let P := Σ y : Y, {c : K // c + σ c = -herm σ (y : Fin n → K) y}
  have hP : Nat.card P = fixCard σ ^ (2 * (n - 2)) * fixCard σ := by
    have hfib : ∀ y : Y, Nat.card {c : K // c + σ c = -herm σ (y : Fin n → K) y} =
        fixCard σ := by
      intro y
      apply card_trace_fiber hσ
      rw [map_neg, herm_self_fixed σ hσ.invol]
    haveI : Fintype Y := Fintype.ofFinite Y
    haveI : ∀ y : Y, Fintype {c : K // c + σ c = -herm σ (y : Fin n → K) y} :=
      fun y => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    rw [hY]
  rw [← hP]
  let f : P → Eg σ e := fun p =>
    have hey : herm σ e (p.1 : Fin n → K) = 0 := mem_perp.mp (hYp p.1.2)
    ⟨eichler hσ.invol he hey p.2.2, eichler_mem_Eg hσ.invol he hey p.2.2⟩
  refine Nat.card_le_card_of_injective f ?_
  rintro ⟨y, c, hc⟩ ⟨y', c', hc'⟩ h
  have h1 := congrArg (fun g : Eg σ e => (g : SUid σ n) • v0) h
  simp only [f] at h1
  rw [eichler_smul_v0 hσ.invol he _ hc hv0, eichler_smul_v0 hσ.invol he _ hc' hv0] at h1
  have h2 : (y : Fin n → K) - y' = ((c' - herm σ (y' : Fin n → K) v0) -
      (c - herm σ (y : Fin n → K) v0)) • e := by
    linear_combination (norm := module) h1
  have h3 : (y : Fin n → K) - y' ∈ Y ⊓ Submodule.span K {e} :=
    ⟨Y.sub_mem y.2 y'.2, h2 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)⟩
  rw [hYe] at h3
  have h4 : (y : Fin n → K) = y' := sub_eq_zero.mp h3
  have hyy : y = y' := Subtype.ext h4
  subst hyy
  rw [sub_self] at h2
  rcases smul_eq_zero.mp h2.symm with h6 | h6
  · have : c = c' := by linear_combination -h6
    subst this; rfl
  · exact absurd h6 he0

end CFSG.Applications.LeanEval.FiveTransitive
