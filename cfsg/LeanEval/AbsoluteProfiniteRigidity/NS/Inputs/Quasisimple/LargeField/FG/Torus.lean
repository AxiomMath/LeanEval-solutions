module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Block

/-!
# Node `lf-FG-torus`: torus corrections for `F4`, `G2` (`det cartan = 1`, so `d = 1`)
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.FG

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.E

theorem fg_torus_cartan (τ : Tag) (hτ : τ = .F4 ∨ τ = .G2) : ∃ B : Fin τ.rank → Fin τ.rank → ℤ,
    ∀ k j, ∑ i, B k i * τ.cartan i j = if j = k then ((1 : ℕ) : ℤ) else 0 := by
  rcases hτ with rfl | rfl
  · exact ⟨![![2, 3, 2, 1], ![3, 6, 4, 2], ![4, 8, 6, 3], ![2, 4, 3, 2]], by decide +kernel⟩
  · exact ⟨![![2, 1], ![3, 2]], by decide +kernel⟩

theorem fg_torus_sg {τ : Tag} (hτ : τ = .F4 ∨ τ = .G2) (K : Type) [Field K] (sg : Bool)
    (k : Fin τ.rank) (lam : Kˣ) : ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * rootElt τ K sg j t * h⁻¹ =
        rootElt τ K sg j ((if j = k then ((lam : K) ^ 1) else 1) * t) := by
  obtain ⟨B, hB⟩ := fg_torus_cartan τ hτ
  cases sg
  · obtain ⟨h, hh⟩ := ex_torus_aux τ 1 B hB K k lam
    refine ⟨h, fun j t => ?_⟩
    have := (hh j t).1
    simpa [rootElt, Units.val_pow_eq_pow_val] using this
  · obtain ⟨h, hh⟩ := ex_torus_aux τ 1 B hB K k lam⁻¹
    refine ⟨h, fun j t => ?_⟩
    have := (hh j t).2
    simpa [rootElt, Units.val_pow_eq_pow_val, inv_pow] using this

end NikolovSegal.Quasisimple.LargeField.FG
