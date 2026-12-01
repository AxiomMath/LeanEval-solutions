module

public import LeanEval.Ore.Lie.TwistedE6.G.Base0
public import CFSG.LieType.Steinberg.TwistedE6.Datum

/-!
# ²E₆ base case (I3-base), layer 1: root groups and `Pos`, `Neg` raise / lower the height grading
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type*} [Field k]

/-- the functional with `Σ_j cHt_j A_{ji} = 1`, i.e. `c = A⁻¹ · 1`: the height grading -/
@[expose] def cHt : Fin (Tag.rank .E6) → ℚ := ![8, 11, 15, 21, 15, 8]

theorem cHt_spec : ∀ i : Fin (Tag.rank .E6), ∑ j, cHt j * (((Tag.cartan .E6) j i : ℤ) : ℚ) = 1 := by
  decide +kernel

theorem gdeg_shift (c : Fin (Tag.rank .E6) → ℚ) (w : Fin (Tag.rank .E6) → ℤ)
    (hc : ∀ i, ∑ j, c j * (((Tag.cartan .E6) j i : ℤ) : ℚ) = (w i : ℚ)) {a b : Fin e6Data.d}
    {γ : Fin (Tag.rank .E6) → ℤ} (h : e6Data.wt b = e6Data.wt a + MinData.toWeight γ) :
    gdeg c b = gdeg c a + ((∑ i, w i * γ i : ℤ) : ℚ) := by
  unfold gdeg
  have hb : ∀ j, (e6Data.wt b j : ℚ) = (e6Data.wt a j : ℚ) + ∑ i, (((Tag.cartan .E6) j i : ℤ) : ℚ) * (γ i : ℚ) := by
    intro j
    have := congrFun h j
    simp only [Pi.add_apply, MinData.toWeight] at this
    rw [this]; push_cast; rfl
  simp_rw [hb, mul_add, Finset.sum_add_distrib]
  congr 1
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hc i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rootOp_lifts (c : Fin (Tag.rank .E6) → ℚ) (w : Fin (Tag.rank .E6) → ℤ)
    (hc : ∀ i, ∑ j, c j * (((Tag.cartan .E6) j i : ℤ) : ℚ) = (w i : ℚ))
    {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (hw : 1 ≤ ∑ i, w i * γ i) :
    LiftsBy (k := k) (gdeg c) 1 (e6Data.rootOp k γ) := by
  intro a b hab
  rcases e6Data_valid.isSignedMap_rootOp (R := k) hγ a with h0 | ⟨b', hb', hs⟩
  · rw [h0] at hab; exact absurd rfl hab
  · have hbb : b = b' := by
      rcases hs with hs | hs <;> rw [hs] at hab <;> by_contra hne <;>
        simp [Finsupp.single_apply, hne, Ne.symm hne] at hab
    subst hbb
    rw [gdeg_shift c w hc hb']
    have : (1 : ℚ) ≤ ((∑ i, w i * γ i : ℤ) : ℚ) := by exact_mod_cast hw
    linarith

end CFSG.LeanEval.Ore.TwistedE6Core
