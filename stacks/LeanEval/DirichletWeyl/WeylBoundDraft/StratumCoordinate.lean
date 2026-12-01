module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalResidueStrata
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteCoordinateSplit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StratumCoordinate
open MeasureTheory PrincipalResidueStrata FiniteCoordinateSplit

theorem not_mem_insert {S : Finset (Fin 4)} {i j : Fin 4} :
    i ∉ Insert.insert j S ↔ i ≠ j ∧ i ∉ S := by
  simp only [Finset.mem_insert,not_or]

/-- The remaining indices after taking one more residue are exactly the old remaining indices except j. -/
def remainingEquiv (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S) :
    {i : Free S // i ≠ ⟨j,hj⟩} ≃ Free (insert j S) where
  toFun i := ⟨i.val.val,by
    simp only [Finset.mem_insert,not_or]
    exact ⟨fun he => i.property (Subtype.ext he),i.val.property⟩⟩
  invFun i := ⟨⟨i.val,(not_mem_insert.mp i.property).2⟩,by
    intro he
    exact (not_mem_insert.mp i.property).1 (congrArg Subtype.val he)⟩
  left_inv i := by cases i; rfl
  right_inv i := rfl

/-- The exact measurable decomposition into moving coordinate and the next residue stratum. -/
def split (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S) :
    Remaining S ≃ᵐ (ℝ × Remaining (insert j S)) :=
  (splitAt (⟨j,hj⟩ : Free S)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Free (insert j S) => ℝ) (remainingEquiv S j hj)))

theorem measurePreserving_split (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S) :
    MeasurePreserving (split S j hj) := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_measurePreserving_piCongrLeft (fun _ : Free (insert j S) => ℝ) (remainingEquiv S j hj))
  simp_rw [← Measure.volume_eq_prod] at h
  exact h.comp (measurePreserving_splitAt (⟨j,hj⟩ : Free S))

def insert (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    (x : ℝ) (y : Remaining (Insert.insert j S)) : Remaining S := (split S j hj).symm (x,y)

theorem integral_eq_insert (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    {F : Remaining S → ℂ} (hF : Integrable F) :
    (∫ t, F t) = ∫ y : Remaining (Insert.insert j S), ∫ x : ℝ, F (insert S j hj x y) := by
  have hm := (measurePreserving_split S j hj).symm (split S j hj)
  rw [← hm.integral_comp' F]
  exact integral_prod_symm _ (hm.integrable_comp_of_integrable hF)

theorem integrable_inner (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    {F : Remaining S → ℂ} (hF : Integrable F) :
    Integrable (fun y : Remaining (Insert.insert j S) => ∫ x : ℝ, F (insert S j hj x y)) := by
  have h := ((measurePreserving_split S j hj).symm (split S j hj)).integrable_comp_of_integrable hF
  exact h.integral_prod_right

@[simp] theorem insert_same (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    (x : ℝ) (y : Remaining (Insert.insert j S)) : insert S j hj x y ⟨j,hj⟩ = x := by
  change (if h : (⟨j,hj⟩ : Free S) = ⟨j,hj⟩ then _ else _) = _
  simp only [dite_true]
  rfl

@[simp] theorem insert_other (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    (x : ℝ) (y : Remaining (Insert.insert j S)) (i : Free (Insert.insert j S)) :
    insert S j hj x y ⟨i.val,(not_mem_insert.mp i.property).2⟩ = y i := by
  have hi : i.val ≠ j := (not_mem_insert.mp i.property).1
  change (if h : (⟨i.val,(not_mem_insert.mp i.property).2⟩ : Free S) = ⟨j,hj⟩ then _ else _) = _
  simp [Subtype.ext_iff,hi]
  rfl

/-- The actual coordinate split agrees with setting the new residue coordinate to one. -/
theorem line_insert (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    (σ : Fin 4 → ℝ) (u x : ℝ) (y : Remaining (Insert.insert j S)) :
    line S (Function.update σ j u) (insert S j hj x y) =
      Function.update (line (Insert.insert j S) σ y) j ((u : ℂ)+(x : ℂ)*Complex.I) := by
  funext i
  by_cases hij : i=j
  · subst i
    simpa using line_free S (Function.update σ j u) (insert S j hj x y) ⟨j,hj⟩
  · rw [Function.update_of_ne hij]
    by_cases hi : i ∈ S
    · rw [line_mem S _ _ hi,line_mem _ _ _ (Finset.mem_insert_of_mem hi)]
    · let k : Free (Insert.insert j S) := ⟨i,by simp [hij,hi]⟩
      have he := insert_other S j hj x y k
      rw [show i = (⟨i,hi⟩ : Free S).val from rfl,line_free]
      rw [show (⟨i,hi⟩ : Free S).val = k.val from rfl,line_free]
      simpa [Function.update_of_ne hij,k] using congrArg (fun a : ℝ => (σ i : ℂ)+(a : ℂ)*Complex.I) he

/-- The residual denominator factors into exactly the moving simple pole and the next stratum denominator. -/
theorem denominator_update (S : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ S)
    (s : Fin 4 → ℂ) (z : ℂ) :
    denominator S (Function.update s j z) = (z-1)*denominator (Insert.insert j S) s := by
  classical
  let k : Free S := ⟨j,hj⟩
  have hsingle : (∏ i : {i : Free S // i=k}, (Function.update s j z i.val.val-1)) = z-1 := by
    rw [Fintype.prod_subsingleton _ (⟨k,rfl⟩ : {i : Free S // i=k})]
    simp [k]
  change (∏ i : Free S, (Function.update s j z i.val-1)) = _
  calc
    _ = (∏ i : {i : Free S // i=k}, (Function.update s j z i.val.val-1)) *
        (∏ i : {i : Free S // i≠k}, (Function.update s j z i.val.val-1)) := by
      convert (Fintype.prod_subtype_mul_prod_subtype (fun i : Free S => i=k)
        (fun i => Function.update s j z i.val-1)).symm using 1
      congr
      apply Subsingleton.elim
    _ = (z-1)*denominator (Insert.insert j S) s := by
      rw [hsingle]
      congr 1
      apply Fintype.prod_equiv (remainingEquiv S j hj)
      intro i
      have hi : i.val.val ≠ j := fun he => i.property (Subtype.ext he)
      simp [Function.update_of_ne hi,remainingEquiv]

end DirichletWeylBound.StratumCoordinate
