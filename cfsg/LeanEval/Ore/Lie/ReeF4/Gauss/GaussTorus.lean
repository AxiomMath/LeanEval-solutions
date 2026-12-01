module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H1

/-!
# ²F₄ Gauss, torus step (S2) assembled from H1′ (proved) and H2′ (`ree4_h2`, still in `Steps`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- **(S2) [proved from `ree4_h2` and `ree4_h1_final`].** -/
theorem ree4_gauss_torus (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {v β : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) (hβ : β ∈ reeBorelPart ReeTag.F4 K m)
    (h1 : v * β ≠ 1) :
    ∃ c v' u' : reeFixed ReeTag.F4 K m, v' ∈ reeF4V m K ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧
      c * (v * β) * c⁻¹ = v' * u' := by
  obtain ⟨c, v', t', x, hv', ht', hx, h⟩ := ree4_h2 hm hK hv hβ h1
  obtain ⟨d, v'', u'', hv'', hu'', h2⟩ := ree4_h1_final hm hK x hv' ht' hx
  exact ⟨d * c, v'', u'', hv'', hu'', by rw [← h2, ← h]; group⟩

end CFSG.LeanEval.Ore
