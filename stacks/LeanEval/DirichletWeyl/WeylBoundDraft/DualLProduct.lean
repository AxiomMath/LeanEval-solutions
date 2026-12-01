module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StripFourth
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedFourthMoment

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DualLProduct

open Complex MeasureTheory

noncomputable local instance {q : ℕ} : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

abbrev Nonprincipal (q : ℕ) := {χ : DirichletCharacter ℂ q // χ ≠ 1}

noncomputable def invEquiv (q : ℕ) : Nonprincipal q ≃ Nonprincipal q where
  toFun χ := ⟨χ.val⁻¹,inv_ne_one.mpr χ.property⟩
  invFun χ := ⟨χ.val⁻¹,inv_ne_one.mpr χ.property⟩
  left_inv χ := by apply Subtype.ext; simp
  right_inv χ := by apply Subtype.ext; simp

theorem continuous_shifted_norm {q : ℕ} [NeZero q] (χ : Nonprincipal q)
    (σ v : ℝ) (sgn : Bool) :
    Continuous (fun t : ℝ => ‖χ.val.LFunction ((σ : ℂ)+I*((if sgn then t+v else -t+v : ℝ) : ℂ))‖) := by
  have hL := (χ.val.differentiable_LFunction χ.property).continuous
  cases sgn <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- Both signs of a shifted vertical line fit into the same symmetric interval. -/
theorem shifted_fourth_le {q : ℕ} [NeZero q] (χ : Nonprincipal q)
    (σ v T R : ℝ) (sgn : Bool) (hT : 0 ≤ T) (hR : T+|v| ≤ R) :
    (∫ t in -T..T, ‖χ.val.LFunction ((σ : ℂ)+I*((if sgn then t+v else -t+v : ℝ) : ℂ))‖^4) ≤
      ∫ t in -R..R, ‖χ.val.LFunction ((σ : ℂ)+I*t)‖^4 := by
  have hc : Continuous (fun t : ℝ => ‖χ.val.LFunction ((σ : ℂ)+I*t)‖^4) := by
    have hL := (χ.val.differentiable_LFunction χ.property).continuous
    fun_prop
  have hshift : (∫ t in -T..T, ‖χ.val.LFunction ((σ : ℂ)+I*((t+v : ℝ) : ℂ))‖^4) ≤
      ∫ t in -R..R, ‖χ.val.LFunction ((σ : ℂ)+I*t)‖^4 := by
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖χ.val.LFunction ((σ : ℂ)+I*t)‖^4) v]
    apply intervalIntegral.integral_mono_interval
    · linarith [neg_abs_le v]
    · linarith
    · linarith [le_abs_self v]
    · exact Filter.Eventually.of_forall fun _ => by positivity
    · exact hc.intervalIntegrable _ _
  cases sgn with
  | true => exact hshift
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have h := intervalIntegral.integral_comp_neg (fun t : ℝ => ‖χ.val.LFunction ((σ : ℂ)+I*((t+v : ℝ) : ℂ))‖^4) (a := -T) (b := T)
    simp only [neg_neg] at h
    rw [h]
    exact hshift

/-- Uniform four-shift product bound in the closed right half-plane, with arbitrary signs
and permutations of the nonprincipal character family. -/
theorem exists_mixed_halfplane_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (σ v : Fin 4 → ℝ) (sgn : Fin 4 → Bool), (∀ i, 1/2 ≤ σ i) →
      ∀ τ : Fin 4 → (Nonprincipal q ≃ Nonprincipal q),
      (∑ χ : Nonprincipal q, ∫ t in -T..T,
        ∏ i : Fin 4, ‖(τ i χ).val.LFunction ((σ i : ℂ)+I*((if sgn i then t+v i else -t+v i : ℝ) : ℂ))‖) ≤
          C * ((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε) := by
  classical
  obtain ⟨C,hC,hb⟩ := StripFourth.exists_nonprincipal_halfplane_fourth ε hε
  refine ⟨C,hC,?_⟩
  intro q _ T hT σ v sgn hσ τ
  let R := T+∑ i : Fin 4, |v i|
  have hR : 1 ≤ R := by
    dsimp [R]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]
  have hshift (i : Fin 4) :
      (∑ χ : Nonprincipal q, ∫ t in -T..T,
        ‖(τ i χ).val.LFunction ((σ i : ℂ)+I*((if sgn i then t+v i else -t+v i : ℝ) : ℂ))‖^4) ≤
          C*((q : ℝ)*R)^(1+ε) := by
    have hi : T+|v i| ≤ R := by
      dsimp [R]; exact add_le_add le_rfl (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
    calc
      _ ≤ ∑ χ : Nonprincipal q, ∫ t in -R..R, ‖(τ i χ).val.LFunction ((σ i : ℂ)+I*t)‖^4 :=
        Finset.sum_le_sum fun χ _ => shifted_fourth_le (τ i χ) (σ i) (v i) T R (sgn i) (by linarith) hi
      _ = ∑ χ : Nonprincipal q, ∫ t in -R..R, ‖χ.val.LFunction ((σ i : ℂ)+I*t)‖^4 :=
        (τ i).sum_comp (fun χ : Nonprincipal q => ∫ t in -R..R, ‖χ.val.LFunction ((σ i : ℂ)+I*t)‖^4)
      _ ≤ _ := hb q R hR (σ i) (hσ i)
  calc
    _ ≤ ∑ χ : Nonprincipal q, (1/4 : ℝ)*∑ i : Fin 4, ∫ t in -T..T,
        ‖(τ i χ).val.LFunction ((σ i : ℂ)+I*((if sgn i then t+v i else -t+v i : ℝ) : ℂ))‖^4 := by
      apply Finset.sum_le_sum
      intro χ _
      exact MixedFourthMoment.integral_prod_four_le _
        (fun i => continuous_shifted_norm (τ i χ) (σ i) (v i) (sgn i)) _ _ (by linarith)
    _ = (1/4 : ℝ)*∑ i : Fin 4, ∑ χ : Nonprincipal q, ∫ t in -T..T,
        ‖(τ i χ).val.LFunction ((σ i : ℂ)+I*((if sgn i then t+v i else -t+v i : ℝ) : ℂ))‖^4 := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ (1/4 : ℝ)*∑ _i : Fin 4, C*((q : ℝ)*R)^(1+ε) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hshift i) (by norm_num)
    _ = _ := by simp [R]

/-- The exact four L-factors in the numerator of Annals (5.16). -/
noncomputable def product {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  ψ.LFunction (s 0) * ψ.LFunction (s 1) * ψ.LFunction (s 2) * ψ⁻¹.LFunction (s 3)

theorem differentiable_product {q : ℕ} [NeZero q] (ψ : Nonprincipal q) :
    Differentiable ℂ (product ψ.val) := by
  have hL := ψ.val.differentiable_LFunction ψ.property
  have hI := ψ.val⁻¹.differentiable_LFunction (inv_ne_one.mpr ψ.property)
  unfold product
  fun_prop

/-- Exact signed vertical slice used by the nonprincipal part of the dual series. -/
noncomputable def verticalSlice (σ v : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℂ :=
  ![(σ 0 : ℂ)+I*(v 0-t), (σ 1 : ℂ)+I*(v 1-t),
    (σ 2 : ℂ)+I*(v 2-t), (σ 3 : ℂ)+I*(v 3+t)]

theorem intervalIntegrable_product {q : ℕ} [NeZero q] (ψ : Nonprincipal q)
    (σ v : Fin 4 → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖product ψ.val (verticalSlice σ v t)‖) volume a b := by
  have hv : Continuous (verticalSlice σ v) := by
    unfold verticalSlice
    fun_prop
  exact ((differentiable_product ψ).continuous.comp hv).norm.intervalIntegrable _ _

/-- The four genuine L-factors in (5.16) satisfy the required shifted moment bound. -/
theorem exists_product_moment_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (σ v : Fin 4 → ℝ), (∀ i, 1/2 ≤ σ i) →
      (∑ ψ : Nonprincipal q, ∫ t in -T..T, ‖product ψ.val (verticalSlice σ v t)‖) ≤
        C*((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := exists_mixed_halfplane_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q _ T hT σ v hσ
  have h := hb q T hT σ v ![false,false,false,true] hσ
    ![Equiv.refl _,Equiv.refl _,Equiv.refl _,invEquiv q]
  simpa only [Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
    Bool.false_eq_true,ite_false,ite_true,Equiv.refl_apply,invEquiv,Equiv.coe_fn_mk,
    product,verticalSlice,norm_mul,add_comm (v 3) T,sub_eq_neg_add,add_comm (v 0),
    add_comm (v 1),add_comm (v 2),add_comm (v 3), Complex.ofReal_add,Complex.ofReal_neg,add_comm] using h

end DirichletWeylBound.DualLProduct
