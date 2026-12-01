module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfA

/-!
# ²E₆(4) node 0: the exact-`3` part of `E y − 1` and its independence on level-one root groups
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the entries of `X` that raise `Gs σ` by exactly `3` -/
@[expose] def ex3 (σ : ℤ) (X : Module.End k (Fin e6Data.d →₀ k)) :
    Fin e6Data.d → Fin e6Data.d → k :=
  fun a b => if Gs σ b = Gs σ a + 3 then X (Finsupp.single a 1) b else 0

theorem ex3_add (σ : ℤ) (X Y : Module.End k (Fin e6Data.d →₀ k)) :
    ex3 σ (X + Y) = ex3 σ X + ex3 σ Y := by
  ext a b
  simp only [ex3, Pi.add_apply]
  split_ifs <;> simp

theorem ex3_smul (σ : ℤ) (c : k) (X : Module.End k (Fin e6Data.d →₀ k)) :
    ex3 σ (c • X) = c • ex3 σ X := by
  ext a b
  simp only [ex3, Pi.smul_apply]
  split_ifs <;> simp

theorem ex3_of_sh6 (σ : ℤ) {X : Module.End k (Fin e6Data.d →₀ k)} (h : Sh (Gs σ) 6 X) :
    ex3 σ X = 0 := by
  ext a b
  simp only [ex3, Pi.zero_apply]
  split_ifs with hb
  · exact h.vanish (by omega)
  · rfl

theorem ex3_rootOp {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (hl : σ * γ (nd 1) = 1) (a b : Fin e6Data.d) :
    ex3 σ (e6Data.rootOp k γ) a b = e6Data.rootOp k γ (Finsupp.single a 1) b := by
  have hex := ex_rootOp_gs (k := k) σ hγ
  have e : 3 * σ * γ (nd 1) = 3 := by rw [mul_assoc, hl]; norm_num
  rw [e] at hex
  unfold ex3
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hex a b (Ne.symm hne))

/-- `ex3` is additive on pairs of elements with shift `≥ 3` -/
theorem ex3_mul_sub (σ : ℤ) {y y' : e6Data_valid.minGroup k}
    (h : Sh (Gs σ) 3 (e6Data_valid.endo k y - 1)) (h' : Sh (Gs σ) 3 (e6Data_valid.endo k y' - 1)) :
    ex3 σ (e6Data_valid.endo k (y * y') - 1) =
      ex3 σ (e6Data_valid.endo k y - 1) + ex3 σ (e6Data_valid.endo k y' - 1) := by
  rw [endo_mul_sub, ex3_add, ex3_add, ex3_of_sh6 σ (Sh.mul h' h), add_zero]

/-- a witness entry singling out one root operator -/
theorem rootOp_witness {γ₀ : Fin (Tag.rank .E6) → ℤ} (hγ₀ : IsRoot .E6 γ₀) :
    ∃ a b : Fin e6Data.d, e6Data.rootOp k γ₀ (Finsupp.single a 1) b ≠ 0 ∧
      ∀ γ, IsRoot .E6 γ → γ ≠ γ₀ → e6Data.rootOp k γ (Finsupp.single a 1) b = 0 := by
  obtain ⟨a, b, ε, hε, he, hw⟩ := e6Data_valid.exists_rootOp_single_ne_zero (k := k) hγ₀
  refine ⟨a, b, ?_, fun γ hγ hne => ?_⟩
  · rw [he]
    rcases hε with rfl | rfl <;> simp
  · by_contra hne0
    have hp := signed_entry (e6Data_valid.isSignedMap_rootOp (R := k) hγ) hne0
    have : MinData.toWeight γ = MinData.toWeight γ₀ := by
      have := hp.symm.trans hw
      exact add_left_cancel this
    exact hne (toWeight_injective posDef_cartan_E6 this)

end CFSG.LeanEval.Ore.TwistedE6Core
