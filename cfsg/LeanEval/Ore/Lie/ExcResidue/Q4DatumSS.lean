module

public import LeanEval.Ore.Lie.ExcResidue.Q4Datum

/-!
# The coset datum at `q = 4` for an arbitrary (e.g. semisimple) `S`

Same as `q4_datum`, with the regular-unipotent facts replaced by hypotheses: fixed-point-freeness of
`lev λ * π S` on both radicals for every `λ ≠ 1`, reality of `π S` under `ω₀`, and the cover for
`ε = ±1`.  Used for `E8(4)`, where `S` is a cyclic semisimple element of `SL₈(4)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

section DatumSS

variable [Finite K] {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

theorem q4_datum_ss (hp : IsPath τ m node) (hπ : PathHomSpec node ε₀ π)
    (hK : Nat.card K = 4)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (hfpfO : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ oppRadical τ K (pathSet node),
      (lev ζ * π S) * y = y * (lev ζ * π S) → y = 1)
    (hfpfR : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ y ∈ parabolicRadical τ K (pathSet node),
      (lev ζ * π S) * y = y * (lev ζ * π S) → y = 1)
    (hcov1 : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ (1 : ℤ) * Q⁻¹))
    (hcovm : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ (-1 : ℤ) * Q⁻¹))
    (ω₀ : adjointGroup τ K)
    (hω_lev : ∀ ζ, (ω₀ : ModGL τ K) * lev ζ * (ω₀ : ModGL τ K)⁻¹ = lev ζ⁻¹)
    (hω_S : (ω₀ : ModGL τ K) * (π S)⁻¹ * (ω₀ : ModGL τ K)⁻¹ = π S)
    (t : ModGL τ K) (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (ht : t = lev ζ * π D) :
    ∃ (a b : ModGL τ K) (S D : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
        (ε : ℤ) (ω : adjointGroup τ K),
      (ε = 1 ∨ ε = -1) ∧
      a ∈ parabolicLevi τ K (pathSet node) ∧ b ∈ parabolicLevi τ K (pathSet node) ∧
      (∀ w ∈ parabolicLevi τ K (pathSet node), a * w = w * a) ∧
      (∀ w ∈ parabolicLevi τ K (pathSet node), b * w = w * b) ∧
      t = a * b * π D ∧
      (∀ y ∈ oppRadical τ K (pathSet node), (a * π S) * y = y * (a * π S) → y = 1) ∧
      (∀ y ∈ parabolicRadical τ K (pathSet node),
        (b * (π S) ^ ε) * y = y * (b * (π S) ^ ε) → y = 1) ∧
      (ω : ModGL τ K) * (a * π S)⁻¹ * (ω : ModGL τ K)⁻¹ = b * (π S) ^ ε ∧
      ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
        ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹) := by
  classical
  set J := pathSet node with hJ
  have hlevL : ∀ ζ, lev ζ ∈ parabolicLevi τ K J := fun ζ => torusGroup_le_parabolicLevi J (hlev_mem ζ)
  have hlevC : ∀ ζ, ∀ w ∈ parabolicLevi τ K J, lev ζ * w = w * lev ζ := fun ζ w hw =>
    levelTorus_commute J ζ (hlev_act ζ) hw
  have hπL : ∀ A, π A ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ
  by_cases hζ : ζ = 1
  · obtain ⟨ζ₀, hζ₀⟩ := exists_units_ne_one hK
    refine ⟨lev ζ₀, lev ζ₀⁻¹, S, D, -1, 1, Or.inr rfl, hlevL _, hlevL _, hlevC _, hlevC _, ?_, ?_, ?_,
      ?_, hcovm⟩
    · rw [ht, hlev_mul, hζ, mul_inv_cancel, hlev_one]
    · exact hfpfO ζ₀ hζ₀
    · intro y hy hc
      have hi : lev ζ₀⁻¹ = (lev ζ₀)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, hlev_mul, inv_mul_cancel, hlev_one]
      have hcomm : lev ζ₀ * π S = π S * lev ζ₀ := hlevC ζ₀ _ (hπL S)
      have e : lev ζ₀⁻¹ * (π S) ^ (-1 : ℤ) = (lev ζ₀ * π S)⁻¹ := by
        rw [hi, zpow_neg_one, mul_inv_rev]
        exact (Commute.inv_inv (show Commute (lev ζ₀) (π S) from hcomm)).eq
      rw [e] at hc
      have hc' : Commute (lev ζ₀ * π S)⁻¹ y := hc
      exact hfpfR ζ₀ hζ₀ y hy hc'.inv_left.eq
    · have hc : lev ζ₀ * π S = π S * lev ζ₀ := hlevC ζ₀ _ (hπL S)
      have hi : lev ζ₀⁻¹ = (lev ζ₀)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, hlev_mul, inv_mul_cancel, hlev_one]
      simp only [OneMemClass.coe_one, one_mul, inv_one, zpow_neg, zpow_one, mul_inv_rev, hi]
      exact (Commute.inv_inv (show Commute (lev ζ₀) (π S) from hc)).eq.symm
  · have hζ2 : ζ ^ 2 ≠ 1 := units_ne_one_pow hK hζ 2 (by norm_num) le_rfl
    refine ⟨lev (ζ ^ 2), lev (ζ ^ 2), S, D, 1, ω₀, Or.inl rfl, hlevL _, hlevL _, hlevC _, hlevC _,
      ?_, hfpfO _ hζ2, ?_, ?_, hcov1⟩
    · rw [ht, hlev_mul]
      congr 2
      have h3 := units_pow_three hK ζ
      calc ζ = ζ * ζ ^ 3 := by rw [h3, mul_one]
        _ = ζ ^ 2 * ζ ^ 2 := by group
    · intro y hy hc
      exact hfpfR _ hζ2 y hy (by simpa using hc)
    · have e : (ω₀ : ModGL τ K) * (lev (ζ ^ 2) * π S)⁻¹ * (ω₀ : ModGL τ K)⁻¹ =
          ((ω₀ : ModGL τ K) * (π S)⁻¹ * (ω₀ : ModGL τ K)⁻¹) *
            ((ω₀ : ModGL τ K) * lev (ζ ^ 2) * (ω₀ : ModGL τ K)⁻¹)⁻¹ := by group
      have hli : (lev (ζ ^ 2)⁻¹)⁻¹ = lev (ζ ^ 2) :=
        inv_eq_of_mul_eq_one_right (by rw [hlev_mul, inv_mul_cancel, hlev_one])
      rw [e, hω_S, hω_lev, hli, zpow_one]
      exact (hlevC (ζ ^ 2) _ (hπL S)).symm

end DatumSS

end CFSG.LeanEval.Ore.ExcResidue
