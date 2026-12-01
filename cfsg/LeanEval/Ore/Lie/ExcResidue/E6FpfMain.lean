module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfFin
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfTorus

/-!
# E6(4): fixed-point-freeness of `lev ζ · π S` on both radicals
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {K : Type} [Field K] [Finite K] [CharP K 2]
  {ε₀ : Fin 6 → Fin 6 → ℤ} {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}

theorem unit_cube_eq (hK : Nat.card K = 4) {u : Kˣ} (hu : u ≠ 1) :
    ((u : K)) ^ 2 + (u : K) + 1 = 0 := by
  have h3 := units_pow_three hK u
  have h3' : (u : K) ^ 3 = 1 := by simpa using congrArg Units.val h3
  have hu' : (u : K) - 1 ≠ 0 := fun h => hu (Units.ext (by simpa [sub_eq_zero] using h))
  refine mul_left_cancel₀ hu' ?_
  linear_combination h3'

theorem hm_E6 : ∀ α ∈ parabolicRadicalRoots Tag.E6 (pathSet nodeE6A5),
    parabolicDegree Tag.E6 (pathSet nodeE6A5) α ≤ (2 : ℕ) := by
  intro α hα
  rw [parabolicDegree_E6A5]
  have : ∀ β ∈ rootFinset Tag.E6, β ⟨1, by decide⟩ ≤ 2 := by decide +kernel
  exact_mod_cast this α (mem_rootFinset.2 hα.1.1)

/-- `lev ζ' · π S` is fixed-point-free on the radical. -/
theorem e6_fpf_rad (hK : Nat.card K = 4) (hπ : PathHomSpec nodeE6A5 ε₀ π) (α : K)
    (hα : α ^ 2 + α + 1 = 0) (S : Matrix.SpecialLinearGroup (Fin 6) K)
    (hS : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat α) (lam : Kˣ) (hlam : lam ≠ 1) :
    ∀ y ∈ parabolicRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K lam * π S) * y = y * (e6lev K lam * π S) → y = 1 := by
  have h3 := units_pow_three hK lam
  have hne := units_ne_one_pow hK hlam
  refine radical_fpf_of_graded_twisted (pathSet nodeE6A5) (e6lev K lam) (π S) lam 2 hm_E6
    (torusGroup_le_parabolicLevi _ (e6lev_mem lam)) (path_hom_mem_levi isPath_E6A5 hπ S)
    (fun d x hx => e6lev_act lam d x hx) ?_
  intro d hd1 hd2 A hA hc
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · refine (e6_eig hK hπ α hα S hS ((lam ^ (-1 : ℤ) : Kˣ) : K) ?_).1 A hA hc
    have hu : lam ^ (-1 : ℤ) ≠ 1 := by
      intro h
      apply hne 2 (by norm_num) le_rfl
      have : lam ^ (2 : ℕ) = (lam ^ (-1 : ℤ))  := by
        rw [zpow_neg, zpow_one]
        exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h3)
      rw [this, h]
    exact unit_cube_eq hK hu
  · refine (e6_eig hK hπ α hα S hS ((lam ^ (-2 : ℤ) : Kˣ) : K) ?_).2.2.1 A hA hc
    have hu : lam ^ (-2 : ℤ) ≠ 1 := by
      intro h
      apply hlam
      have : lam ^ (-2 : ℤ) = lam := by
        have : lam ^ (-2 : ℤ) = (lam ^ (2 : ℕ))⁻¹ := by rw [zpow_neg]; simp
        rw [this]
        exact (inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact h3))
      rw [← this]; exact h
    exact unit_cube_eq hK hu

/-- `lev ζ' · π S` is fixed-point-free on the opposite radical. -/
theorem e6_fpf_opp (hK : Nat.card K = 4) (hπ : PathHomSpec nodeE6A5 ε₀ π) (α : K)
    (hα : α ^ 2 + α + 1 = 0) (S : Matrix.SpecialLinearGroup (Fin 6) K)
    (hS : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat α) (lam : Kˣ) (hlam : lam ≠ 1) :
    ∀ y ∈ oppRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K lam * π S) * y = y * (e6lev K lam * π S) → y = 1 := by
  have hne := units_ne_one_pow hK hlam
  refine oppRadical_fpf_of_graded_twisted (pathSet nodeE6A5) (e6lev K lam) (π S) lam 2 hm_E6
    (torusGroup_le_parabolicLevi _ (e6lev_mem lam)) (path_hom_mem_levi isPath_E6A5 hπ S)
    (fun d x hx => e6lev_act lam d x hx) ?_
  intro d hd1 hd2 A hA hc
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · refine (e6_eig hK hπ α hα S hS ((lam ^ (1 : ℤ) : Kˣ) : K) ?_).2.1 A hA hc
    exact unit_cube_eq hK (by simpa using hlam)
  · refine (e6_eig hK hπ α hα S hS ((lam ^ (2 : ℤ) : Kˣ) : K) ?_).2.2.2 A hA hc
    exact unit_cube_eq hK (by simpa using hne 2 (by norm_num) le_rfl)


theorem inv_twist (P : ModGL Tag.E6 K) (A : Module.End K (RootModule Tag.E6 K)) (u : Kˣ)
    (h : ((P⁻¹ : ModGL Tag.E6 K) : Module.End K (RootModule Tag.E6 K)) * A =
      (u : K) • (A * ((P⁻¹ : ModGL Tag.E6 K) : Module.End K (RootModule Tag.E6 K)))) :
    (P : Module.End K (RootModule Tag.E6 K)) * A =
      ((u⁻¹ : Kˣ) : K) • (A * (P : Module.End K (RootModule Tag.E6 K))) := by
  have hPP : (P : Module.End K (RootModule Tag.E6 K)) *
      ((P⁻¹ : ModGL Tag.E6 K) : Module.End K (RootModule Tag.E6 K)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPP' : ((P⁻¹ : ModGL Tag.E6 K) : Module.End K (RootModule Tag.E6 K)) *
      (P : Module.End K (RootModule Tag.E6 K)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1 : A * (P : Module.End K (RootModule Tag.E6 K)) =
      (u : K) • ((P : Module.End K (RootModule Tag.E6 K)) * A) := by
    calc A * (P : Module.End K (RootModule Tag.E6 K))
        = ((P : Module.End K (RootModule Tag.E6 K)) *
            (((P⁻¹ : ModGL Tag.E6 K) : Module.End K (RootModule Tag.E6 K)) * A)) *
              (P : Module.End K (RootModule Tag.E6 K)) := by
          rw [← mul_assoc, hPP, one_mul]
      _ = (u : K) • ((P : Module.End K (RootModule Tag.E6 K)) * A) := by
          rw [h, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc (P * A), hPP', mul_one]
  rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- `lev ζ₀⁻¹ · (π S)⁻¹` is fixed-point-free on the radical. -/
theorem e6_fpf_rad_inv (hK : Nat.card K = 4) (hπ : PathHomSpec nodeE6A5 ε₀ π) (α : K)
    (hα : α ^ 2 + α + 1 = 0) (S : Matrix.SpecialLinearGroup (Fin 6) K)
    (hS : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat α) (ζ₀ : Kˣ) (hζ₀ : ζ₀ ≠ 1) :
    ∀ y ∈ parabolicRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K ζ₀⁻¹ * (π S) ^ (-1 : ℤ)) * y = y * (e6lev K ζ₀⁻¹ * (π S) ^ (-1 : ℤ)) → y = 1 := by
  have hlam : ζ₀⁻¹ ≠ 1 := by simpa using hζ₀
  have hne := units_ne_one_pow hK hζ₀
  have hne' := units_ne_one_pow hK hlam
  rw [zpow_neg, zpow_one]
  refine radical_fpf_of_graded_twisted (pathSet nodeE6A5) (e6lev K ζ₀⁻¹) (π S)⁻¹ ζ₀⁻¹ 2 hm_E6
    (torusGroup_le_parabolicLevi _ (e6lev_mem _))
    (inv_mem (path_hom_mem_levi isPath_E6A5 hπ S))
    (fun d x hx => e6lev_act ζ₀⁻¹ d x hx) ?_
  intro d hd1 hd2 A hA hc
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · have h2 := inv_twist (π S) A (ζ₀⁻¹ ^ (-1 : ℤ)) hc
    refine (e6_eig hK hπ α hα S hS _ ?_).1 A hA h2
    apply unit_cube_eq hK
    simpa using hζ₀
  · have h2 := inv_twist (π S) A (ζ₀⁻¹ ^ (-2 : ℤ)) hc
    refine (e6_eig hK hπ α hα S hS _ ?_).2.2.1 A hA h2
    apply unit_cube_eq hK
    have : (ζ₀⁻¹ ^ (-2 : ℤ))⁻¹ = ζ₀⁻¹ ^ 2 := by rw [zpow_neg, inv_inv]; simp
    rw [this]
    exact hne' 2 (by norm_num) le_rfl

end CFSG.LeanEval.Ore.ExcResidue
