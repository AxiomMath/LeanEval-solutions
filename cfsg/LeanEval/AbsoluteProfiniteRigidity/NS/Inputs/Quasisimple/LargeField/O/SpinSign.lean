module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSignOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSignPM

/-!
# Spin exactness: the central kernel of `Spin` is absorbed by `L₀` slots (node `om_lf_spinsign`)

For `ζ ∈ Z(Spin)` a slot `twComm (γ * conj a) w = w⁻¹ γ(a w a⁻¹)`.  Central elements `1, N` are products
of the centres of the two twin long-root `SL₂`'s `f(-1) f'(-1)` (`longSL2_neg_one_mul_twin`); every
automorphism, corrected by a common inner automorphism, preserves each long-root `SL₂` (perfect-subgroup
argument + standard form `spin_aut_std_*` + `D_root`), so `AutCover` of `SL₂` (`sl2_autCover`) applies.
The remaining part of the centre of `Spin⁺`/`Spin⁻` (`ω`, `ℤ/4`) is the sub-leaf
`spin_sign_plus_gap`/`spin_sign_minus_gap`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open CFSG.LieType.Universal.Spin

/-- **Spin exactness, odd.** -/
theorem spin_sign_odd : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → (2 : K) ≠ 0 →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadOdd n K)), ∃ a : Fin L₀ → spinGroup (quadOdd n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadOdd n K)), ∃ y : Fin L₀ → spinGroup (quadOdd n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) :=
  spin_sign_odd'

/-- **Spin exactness, plus.** -/
theorem spin_sign_plus : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 5 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadPlus n K)), ∃ a : Fin L₀ → spinGroup (quadPlus n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadPlus n K)), ∃ y : Fin L₀ → spinGroup (quadPlus n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) :=
  spin_sign_plus'

/-- **Spin exactness, minus.** -/
theorem spin_sign_minus : ∃ K₀ L₀ : ℕ, ∀ (n : ℕ), 4 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (b c : K), (∀ s : K, s ^ 2 + b * s + c ≠ 0) →
    ∀ γ : Fin L₀ → MulAut (spinGroup (quadMinus n K b c)), ∃ a : Fin L₀ → spinGroup (quadMinus n K b c),
      ∀ z ∈ Subgroup.center (spinGroup (quadMinus n K b c)),
        ∃ y : Fin L₀ → spinGroup (quadMinus n K b c),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) :=
  spin_sign_minus'

end NikolovSegal.Quasisimple.LargeField.O
