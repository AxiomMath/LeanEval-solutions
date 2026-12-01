module

public import LeanEval.Ore.Lie.ExcResidue.RGCoset
public import LeanEval.Ore.Lie.ExcResidue.RegUnipCover
public import LeanEval.Ore.Lie.ExcResidue.ChainUnip

/-!
# The coset datum at `q = 4` (exceptional residue)

For `|K| = 4` (so `Kˣ` has order 3) and the chain regular unipotent `S = tv₀₁ ⋯ tv_{m-1,m}`:
given a family `lev ζ` of level-torus elements, a splitting `t = lev ζ * π D` of every torus
element, and an inverter `ω₀` of `lev ζ` and of `π S`, build the `hdatum` of
`rg_coset_mem_commutatorSet`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem units_pow_three [Finite K] (hK : Nat.card K = 4) (ζ : Kˣ) : ζ ^ 3 = 1 := by
  have : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  rw [← this]
  exact pow_card_eq_one'

theorem units_ne_one_pow [Finite K] (hK : Nat.card K = 4) {ζ : Kˣ} (hζ : ζ ≠ 1) :
    ∀ k : ℕ, 0 < k → k ≤ 2 → ζ ^ k ≠ 1 := by
  intro k hk hk2 h
  have h3 := units_pow_three hK ζ
  interval_cases k
  · exact hζ (by simpa using h)
  · apply hζ
    have : ζ = ζ ^ 3 * (ζ ^ 2)⁻¹ := by group
    rw [this, h3, h]; simp

theorem exists_units_ne_one [Finite K] (hK : Nat.card K = 4) : ∃ ζ : Kˣ, ζ ≠ 1 := by
  have : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  by_contra h
  push Not at h
  haveI : Subsingleton Kˣ := ⟨fun a b => (h a).trans (h b).symm⟩
  have := Finite.card_le_one_iff_subsingleton.2 this
  omega

section Datum

variable [Finite K] [CharP K 2] {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

/-- The coset datum for a torus element `t = lev ζ * π D`. -/
theorem q4_datum (hp : IsPath τ m node) (hπ : PathHomSpec node ε₀ π)
    (hK : Nat.card K = 4) (hm1 : 1 ≤ m) (hcop : Nat.Coprime (m + 1) (Nat.card K - 1))
    (mm : ℕ) (hmm : mm ≤ 2)
    (hrad : ∀ α ∈ parabolicRadicalRoots τ (pathSet node), parabolicDegree τ (pathSet node) α ≤ mm)
    (lev : Kˣ → ModGL τ K)
    (hlev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K)
    (hlev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ'))
    (hlev_one : lev 1 = 1)
    (hlev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (ω₀ : adjointGroup τ K)
    (hω_lev : ∀ ζ, (ω₀ : ModGL τ K) * lev ζ * (ω₀ : ModGL τ K)⁻¹ = lev ζ⁻¹)
    (hω_S : (ω₀ : ModGL τ K) * (π (twProd K m (chainWord m)))⁻¹ * (ω₀ : ModGL τ K)⁻¹ =
      π (twProd K m (chainWord m)))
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
  set S : Matrix.SpecialLinearGroup (Fin (m + 1)) K := twProd K m (chainWord m) with hS
  have hSreg : IsRegUnip (S : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := chain_isRegUnip m
  have hn2 : 2 ≤ m + 1 := by omega
  have h4 : 4 ≤ Nat.card K := by omega
  have hlevL : ∀ ζ, lev ζ ∈ parabolicLevi τ K J := fun ζ => torusGroup_le_parabolicLevi J (hlev_mem ζ)
  have hlevC : ∀ ζ, ∀ w ∈ parabolicLevi τ K J, lev ζ * w = w * lev ζ := fun ζ w hw =>
    levelTorus_commute J ζ (hlev_act ζ) hw
  have hlam : ∀ ζ : Kˣ, ζ ≠ 1 → ∀ k : ℕ, 0 < k → k ≤ mm → ζ ^ k ≠ 1 := fun ζ hζ k hk hkm =>
    units_ne_one_pow hK hζ k hk (by omega)
  have hπL : ∀ A, π A ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ
  have hunS : ∃ N : ℕ, (((π S : ModGL τ K) : Module.End K (RootModule τ K)) - 1) ^ N = 0 :=
    unip_image hn2 π S hSreg
  have hunSi : ∃ N : ℕ, (((π S⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) - 1) ^ N = 0 :=
    unip_image hn2 π S⁻¹ (isRegUnip_inv_SL hSreg)
  by_cases hζ : ζ = 1
  · -- trivial coset: `a = lev ζ₀`, `b = lev ζ₀⁻¹`, `ε = -1`, `ω = 1`
    obtain ⟨ζ₀, hζ₀⟩ := exists_units_ne_one hK
    have hζ₀i : ζ₀⁻¹ ≠ 1 := fun h => hζ₀ (inv_eq_one.1 h)
    refine ⟨lev ζ₀, lev ζ₀⁻¹, S, D, -1, 1, Or.inr rfl, hlevL _, hlevL _, hlevC _, hlevC _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht, hlev_mul, hζ, mul_inv_cancel, hlev_one]
    · exact oppRadical_fpf J mm hrad (lev ζ₀) (π S) ζ₀ (hlev_act ζ₀) (hπL S) hunS (hlam ζ₀ hζ₀)
    · intro y hy hc
      refine radical_fpf J mm hrad (lev ζ₀⁻¹) (π S⁻¹) ζ₀⁻¹ (hlev_act ζ₀⁻¹) (hπL _) hunSi
        (hlam _ hζ₀i) y hy ?_
      simpa [zpow_neg, map_inv] using hc
    · have hc : lev ζ₀ * π S = π S * lev ζ₀ := hlevC ζ₀ _ (hπL S)
      have hi : lev ζ₀⁻¹ = (lev ζ₀)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, hlev_mul, inv_mul_cancel, hlev_one]
      simp only [OneMemClass.coe_one, one_mul, inv_one, zpow_neg, zpow_one, mul_inv_rev, hi]
      exact (Commute.inv_inv (show Commute (lev ζ₀) (π S) from hc)).eq.symm
    · exact fun A => regUnip_cover hn2 h4 hcop hSreg (Or.inr rfl) A
  · have hζ2 : ζ ^ 2 ≠ 1 := units_ne_one_pow hK hζ 2 (by norm_num) le_rfl
    refine ⟨lev (ζ ^ 2), lev (ζ ^ 2), S, D, 1, ω₀, Or.inl rfl, hlevL _, hlevL _, hlevC _, hlevC _,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht, hlev_mul]
      congr 2
      have h3 := units_pow_three hK ζ
      calc ζ = ζ * ζ ^ 3 := by rw [h3, mul_one]
        _ = ζ ^ 2 * ζ ^ 2 := by group
    · exact oppRadical_fpf J mm hrad (lev (ζ ^ 2)) (π S) (ζ ^ 2) (hlev_act _) (hπL S) hunS
        (hlam _ hζ2)
    · intro y hy hc
      exact radical_fpf J mm hrad (lev (ζ ^ 2)) (π S) (ζ ^ 2) (hlev_act _) (hπL S) hunS
        (hlam _ hζ2) y hy (by simpa using hc)
    · have e : (ω₀ : ModGL τ K) * (lev (ζ ^ 2) * π S)⁻¹ * (ω₀ : ModGL τ K)⁻¹ =
          ((ω₀ : ModGL τ K) * (π S)⁻¹ * (ω₀ : ModGL τ K)⁻¹) *
            ((ω₀ : ModGL τ K) * lev (ζ ^ 2) * (ω₀ : ModGL τ K)⁻¹)⁻¹ := by group
      have hli : (lev (ζ ^ 2)⁻¹)⁻¹ = lev (ζ ^ 2) :=
        inv_eq_of_mul_eq_one_right (by rw [hlev_mul, inv_mul_cancel, hlev_one])
      rw [e, hω_S, hω_lev, hli, zpow_one]
      exact (hlevC (ζ ^ 2) _ (hπL S)).symm
    · exact fun A => regUnip_cover hn2 h4 hcop hSreg (Or.inl rfl) A

end Datum

end CFSG.LeanEval.Ore.ExcResidue
