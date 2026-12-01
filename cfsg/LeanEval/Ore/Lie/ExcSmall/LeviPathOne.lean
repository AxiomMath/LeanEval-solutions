module

public import LeanEval.Ore.Lie.ExcSmall.LeviPath

/-! The `m = 1` (rank-one, `A₁`) instance of `PathHomSpec`, from `simpleRootSL2`. -/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley Matrix

variable {τ : Tag} {K : Type} [Field K]

theorem isPath_one (i : Fin τ.rank) : IsPath τ 1 (fun _ => i) where
  inj := fun a b _ => Subsingleton.elim a b
  adj := fun a b h => by
    have := a.2; have := b.2; omega
  nonadj := fun a b h => by
    have := a.2; have := b.2; omega

theorem pathHomSpec_one (i : Fin τ.rank) :
    PathHomSpec (K := K) (fun _ : Fin 1 => i) (fun _ _ => 1)
      (simpleRootSL2 τ K i : Matrix.SpecialLinearGroup (Fin 2) K →* ModGL τ K) := by
  refine ⟨fun _ _ => Or.inl rfl, fun a b hab c => ?_⟩
  have hu : Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) c = uSL c := by
    apply Subtype.ext; ext x y; fin_cases x <;> fin_cases y <;>
      simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, uSL, Matrix.single_apply]
  have hv : Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) (by decide) c = vSL c := by
    apply Subtype.ext; ext x y; fin_cases x <;> fin_cases y <;>
      simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, vSL, Matrix.single_apply]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · show _ = _
    simp only [Fin.zero_eta, Fin.mk_one]
    rw [hu, simpleRootSL2_uSL]
    have : pathRoot (fun _ : Fin 1 => i) 0 1 = Pi.single i 1 := by
      simp [pathRoot, Fin.sum_univ_one]
    rw [this, pinnedX_single]; simp
  · show _ = _
    simp only [Fin.zero_eta, Fin.mk_one]
    rw [hv, simpleRootSL2_vSL]
    have : pathRoot (fun _ : Fin 1 => i) 1 0 = -Pi.single i 1 := by
      simp [pathRoot, Fin.sum_univ_one]
    rw [this, pinnedX_neg_single]; simp
  · exact absurd rfl hab

end CFSG.LeanEval.Ore.ExcSmall
