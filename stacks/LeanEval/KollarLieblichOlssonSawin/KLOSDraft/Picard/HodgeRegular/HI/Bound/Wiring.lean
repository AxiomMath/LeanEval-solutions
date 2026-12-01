module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafE

set_option maxSynthPendingDepth 3

/-!
# Wiring of `bounded_h0_of_degree` from the leaves of `HI/Bound/Leaves.lean`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

/-- `h⁰(M) ≤ h⁰(M ⊗ P⁻¹) + h⁰(𝒪_C) + max 0 (P·M)` for integral `C = Z(s)`. -/
theorem h0_step [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P]
    (s : Γ(P, ⊤)) (hs : s ≠ 0) (hC : IsIntegral (zeroSub P s)) (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    (hh g M 0 : ℤ) ≤ hh g (Stacks.Duality.tensorModule M (Stacks.Duality.dualModule P)) 0 +
      hh (zeroι P s ≫ g) (SheafOfModules.unit (zeroSub P s).ringCatSheaf) 0 +
      max 0 (intersect2 g hdim.le P M) := by
  haveI := hC
  obtain ⟨hd, hdeg⟩ := deg_restrict_eq_proved (g := g) hdim P s hs M
  have h1 := D.h0_le_add_restrict_proved (g := g) P s hs M
  have h2 := h0_le_of_integral_curve_proved (zeroι P s ≫ g) hd
    ((Scheme.Modules.pullback (zeroι P s)).obj M)
  rw [hdeg] at h2
  have h1' := (Int.ofNat_le.mpr h1 : ((hh g M 0 : ℕ) : ℤ) ≤ _)
  push_cast at h1'
  linarith

/-- **`bounded_h0_of_degree`**, assembled from the leaves. -/
theorem bounded_h0_of_degree' [CharZero k] [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hreg : IsRegular Y) (hdim : topologicalKrullDim Y = 2) (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple Y A) (e : ℤ) :
    ∃ B : ℕ, ∀ (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M],
      intersect2 g hdim.le A M = e → hh g M 0 ≤ B := by
  obtain ⟨m, hm, s, hs, hC⟩ := LeafA.exists_integral_zeroScheme_proved (g := g) hreg hdim A hA
  set δ : ℤ := (m : ℤ) * intersect2 g hdim.le A A with hδ
  have hAA : 0 < intersect2 g hdim.le A A := need_pos_of_ample hdim A hA
  have hδpos : 0 < δ := by rw [hδ]; exact mul_pos (by exact_mod_cast hm) hAA
  have hPA : intersect2 g hdim.le (tw A (m:ℤ)) A = δ := need_bil_tw_left hdim.le A A (m:ℤ)
  have hPM : ∀ (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M],
      intersect2 g hdim.le (tw A (m:ℤ)) M = m * intersect2 g hdim.le A M := fun M _ => need_bil_tw_left hdim.le A M (m:ℤ)
  set c0 := hh (zeroι (tw A (m:ℤ)) s ≫ g) (SheafOfModules.unit (zeroSub (tw A (m:ℤ)) s).ringCatSheaf) 0 with hc0
  have key : ∀ j : ℕ, ∃ B : ℕ, ∀ (M : Y.Modules)
      [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M],
      intersect2 g hdim.le A M < j * δ → hh g M 0 ≤ B := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, fun M _ hM => ?_⟩
      by_contra hne
      have := intersect2_nonneg_of_h0_pos_proved (g := g) hdim A M hA (Nat.pos_of_ne_zero (by omega))
      simp at hM
      omega
    | succ j ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B + c0 + (m * ((j + 1 : ℕ) * δ)).toNat, fun M _ hM => ?_⟩
      have hstep := h0_step (g := g) hdim (tw A (m:ℤ)) s hs hC M
      have hM' : intersect2 g hdim.le A
          (Stacks.Duality.tensorModule M (Stacks.Duality.dualModule (tw A (m:ℤ)))) < j * δ := by
        rw [intersect2_comm, need_tensor_left, need_dual_left, hPA, intersect2_comm] 
        push_cast at hM
        linarith
      have h1 := hB _ hM'
      rw [hPM] at hstep
      have h2 : max 0 ((m : ℤ) * intersect2 g hdim.le A M) ≤ ((m * ((j + 1 : ℕ) * δ)).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by positivity)]
        apply max_le (by positivity)
        have : (0 : ℤ) < m := by exact_mod_cast hm
        push_cast at hM ⊢
        nlinarith
      have : (hh g M 0 : ℤ) ≤ B + c0 + ((m * ((j + 1 : ℕ) * δ)).toNat : ℤ) := by
        have h1z : (hh g (Stacks.Duality.tensorModule M (Stacks.Duality.dualModule (tw A (m:ℤ)))) 0 : ℤ) ≤ B := by
          exact_mod_cast h1
        linarith
      exact_mod_cast this
  obtain ⟨B, hB⟩ := key (e.toNat + 1)
  refine ⟨B, fun M _ hM => hB M ?_⟩
  rw [hM]
  have h1 : e ≤ (e.toNat : ℤ) := Int.self_le_toNat e
  push_cast
  nlinarith

end KLOS.HI

end
