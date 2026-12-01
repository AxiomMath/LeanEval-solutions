module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Pending

/-!
# `real_F4`: the inverter for `π (c7, c3)` in `F4(2)`

`w₀ = -1` on `F4`, so (char 2, no signs) `n_{w₀}` conjugates `π(tv i k)` to `π(tv k i)` on both
Levi components.  GENERATED data: `numerics/exc-residue/q2bit_f4.py`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue

@[expose] def wF4 : List (Fin Tag.F4.rank) := [0, 1, 0, 2, 1, 0, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 3]
@[expose] def lS3 : List (Fin 3 × Fin 3) := [(0, 2), (1, 2), (2, 1), (1, 0), (1, 2)]
@[expose] def lR3 : List (Fin 3 × Fin 3) := [(0, 2), (2, 0)]
@[expose] def lS2 : List (Fin 2 × Fin 2) := [(0, 1), (1, 0)]
@[expose] def lR2 : List (Fin 2 × Fin 2) := []

theorem hw_A2 : ∀ i k : Fin 3, i ≠ k →
    wordImage Tag.F4 wF4 (pathRoot nodeF4A2 i k) = pathRoot nodeF4A2 k i := by
  decide +kernel

theorem hw_A1 : ∀ i k : Fin 2, i ≠ k →
    wordImage Tag.F4 wF4 (pathRoot nodeF4A1 i k) = pathRoot nodeF4A1 k i := by
  decide +kernel

theorem twProd_lS3 : twProd F2 2 lS3 = c7 := by apply Subtype.ext; decide +kernel
theorem twProd_lS2 : twProd F2 1 lS2 = c3 := by apply Subtype.ext; decide +kernel

theorem srf3 : twProd F2 2 lS3 * twProd F2 2 lR3 * twProd F2 2 (lS3.map Prod.swap) = twProd F2 2 lR3 := by
  apply Subtype.ext; decide +kernel

theorem srf2 : twProd F2 1 lS2 * twProd F2 1 lR2 * twProd F2 1 (lS2.map Prod.swap) = twProd F2 1 lR2 := by
  apply Subtype.ext; decide +kernel

section general

variable {τ : Tag} {K : Type} [Field K] [CharP K 2] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem swap_tv {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node k i) (i k : Fin (m + 1)) :
    nWord τ K w * π (tv K m i k) * (nWord τ K w)⁻¹ = π (tv K m k i) := by
  by_cases h : i = k
  · subst h
    simp [tv]
  · have h' : k ≠ i := fun e => h e.symm
    simp only [tv, h, h', dif_neg, not_false_eq_true]
    rw [hπ.2 i k h 1, hπ.2 k i h' 1, nWord_conj_pinnedX w (pathRoot_isRoot hp h), hw i k h,
      cast_eq_one_of_sign (hπ.1 i k), cast_eq_one_of_sign (hπ.1 k i)]

theorem swap_twProd {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε π) (hp : IsPath τ m node) (w : List (Fin τ.rank))
    (hw : ∀ i k : Fin (m + 1), i ≠ k →
      wordImage τ w (pathRoot node i k) = pathRoot node k i)
    (l : List (Fin (m + 1) × Fin (m + 1))) :
    nWord τ K w * π (twProd K m l) * (nWord τ K w)⁻¹ = π (twProd K m (l.map Prod.swap)) := by
  induction l with
  | nil => simp [twProd]
  | cons a l ih =>
    have e1 : twProd K m (a :: l) = tv K m a.1 a.2 * twProd K m l := by simp [twProd]
    have e2 : twProd K m ((a :: l).map Prod.swap) =
        tv K m a.2 a.1 * twProd K m (l.map Prod.swap) := by
      simp [twProd]
    rw [e1, e2, map_mul, map_mul]
    calc nWord τ K w * (π (tv K m a.1 a.2) * π (twProd K m l)) * (nWord τ K w)⁻¹
        = (nWord τ K w * π (tv K m a.1 a.2) * (nWord τ K w)⁻¹) *
          (nWord τ K w * π (twProd K m l) * (nWord τ K w)⁻¹) := by group
      _ = _ := by rw [swap_tv hπ hp w hw, ih]

/-- abstract reality: `n π(S) n⁻¹ = π F`, `S R F = R` gives an inverter. -/
theorem inverting_abstract {H : Type} [Group H] (π : H →* ModGL τ K) (n : ModGL τ K)
    (hn : n ∈ adjointGroup τ K) (S R F : H) (hR : π R ∈ adjointGroup τ K)
    (hF : n * π S * n⁻¹ = π F) (h : S * R * F = R) :
    ∃ ω : adjointGroup τ K, (ω : ModGL τ K) * (π S)⁻¹ * (ω : ModGL τ K)⁻¹ = π S := by
  refine ⟨⟨π R * n, mul_mem hR hn⟩, ?_⟩
  have hS : S = R * F⁻¹ * R⁻¹ := by
    calc S = S * R * F * F⁻¹ * R⁻¹ := by group
      _ = R * F⁻¹ * R⁻¹ := by rw [h]
  have hn' : n * (π S)⁻¹ * n⁻¹ = (π F)⁻¹ := by
    rw [← hF]; group
  show π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π S
  calc π R * n * (π S)⁻¹ * (π R * n)⁻¹ = π R * (n * (π S)⁻¹ * n⁻¹) * (π R)⁻¹ := by group
    _ = π (R * F⁻¹ * R⁻¹) := by rw [hn']; simp [map_mul, map_inv]
    _ = π S := by rw [← hS]

end general

theorem real_F4' {π : SL 3 × SL 2 →* ModGL Tag.F4 F2} (h : TwoHomSpec nodeF4A2 nodeF4A1 π) :
    ∃ ω : adjointGroup Tag.F4 F2,
      (ω : ModGL Tag.F4 F2) * (π SF4)⁻¹ * (ω : ModGL Tag.F4 F2)⁻¹ = π SF4 := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  have hS : SF4 = (twProd F2 2 lS3, twProd F2 1 lS2) := by
    rw [twProd_lS3, twProd_lS2]; rfl
  refine inverting_abstract π (nWord Tag.F4 F2 wF4) (nWord_mem wF4) SF4
    (twProd F2 2 lR3, twProd F2 1 lR2)
    (twProd F2 2 (lS3.map Prod.swap), twProd F2 1 (lS2.map Prod.swap)) ?_ ?_ ?_
  · rw [hπ]; exact mul_mem (twProd_mem h₁ _) (twProd_mem h₂ _)
  · rw [hS, hπ, hπ]
    have e1 := swap_twProd (K := F2) h₁ isPath_F4A2 wF4 hw_A2 lS3
    have e2 := swap_twProd (K := F2) h₂ isPath_F4A1 wF4 hw_A1 lS2
    calc nWord Tag.F4 F2 wF4 * (π₁ (twProd F2 2 lS3) * π₂ (twProd F2 1 lS2)) *
          (nWord Tag.F4 F2 wF4)⁻¹
        = (nWord Tag.F4 F2 wF4 * π₁ (twProd F2 2 lS3) * (nWord Tag.F4 F2 wF4)⁻¹) *
          (nWord Tag.F4 F2 wF4 * π₂ (twProd F2 1 lS2) * (nWord Tag.F4 F2 wF4)⁻¹) := by group
      _ = _ := by rw [e1, e2]
  · rw [hS]
    exact Prod.ext srf3 srf2

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
