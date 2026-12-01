module

public import LeanEval.Ore.Lie.TwistedE6.G.Base3
public import CFSG.LieType.Chevalley.WeylRoots

/-!
# ²E₆ base case (I3-base), layer 4: `Rad j` and `NegRad j` lift the node-`j` gradings; `tw_raises_two`, `tw_lowers_two`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k] (θ : k →+* k)

theorem out_pos (j : Fin (Tag.rank .F4)) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (hpos : 0 < ht γ) (hne : proj γ ≠ Pi.single j 1) : 1 ≤ ∑ i, wOut j i * γ i := by
  obtain ⟨n, hn, rfl⟩ := (RootCertificate.isRoot_iff (Tag.rootCertificate_check .E6)).1 hγ
  exact out_pos_fin n hn j hpos hne

theorem out_neg (j : Fin (Tag.rank .F4)) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (hneg : ht γ < 0) (hne : proj γ ≠ -Pi.single j 1) : 1 ≤ ∑ i, (-wOut j i) * γ i := by
  have hγ' : IsRoot .E6 (-γ) := CFSG.LieType.Chevalley.IsRoot.neg hγ
  have h := out_pos j hγ' (by simp only [ht, Pi.neg_apply, Finset.sum_neg_distrib]; simp [ht] at hneg; omega)
    (fun h => hne (by
      have h2 : proj (-γ) = -proj γ := map_neg proj γ
      rw [h2] at h
      have := congrArg Neg.neg h
      simpa using this))
  simpa [neg_mul, mul_neg, Finset.sum_neg_distrib] using h

end CFSG.LeanEval.Ore.TwistedE6Core
