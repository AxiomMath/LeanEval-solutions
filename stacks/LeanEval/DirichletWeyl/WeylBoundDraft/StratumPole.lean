module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalCoarseGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinContourShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalPoleMajorant

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StratumPole
open Complex Real MeasureTheory Set Filter ProductMellin PrincipalDualRegularization
open scoped Topology ContDiff
variable {q : ℕ} [NeZero q]

/-- Genuine filled numerator divided by the constant denominator of the remaining stratum. -/
def filled (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ) (s : Fin 4 → ℂ)
    (j : Fin 4) (D : ℂ) (z : ℂ) : ℂ :=
  mellin f (Function.update s j z)*regularized χ (Function.update s j z)/D

theorem differentiableAt_filled (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : Continuous f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    (s : Fin 4 → ℂ) (j : Fin 4) (D : ℂ) (z : ℂ)
    (hs : ∀ i, 1/2 < (Function.update s j z i).re) : DifferentiableAt ℂ (filled χ f s j D) z := by
  have hp : Differentiable ℂ (fun z : ℂ => Function.update s j z) := by
    apply differentiable_pi.mpr
    intro i
    by_cases hij : i = j
    · subst i
      simp
    · simp [Function.update,hij]
  exact ((MellinHolomorphy.differentiable_mellin_update hf ha hsupp s j z).mul
    ((differentiableAt_regularized hq χ hχ _ hs).comp z (hp z))).div_const _

/-- Uniform inverse-square decay of the actual filled principal Mellin numerator. -/
theorem exists_filled_majorant (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {r : ℝ} (hr : 1/2 < r) (s : Fin 4 → ℂ) (hs : ∀ i, r ≤ (s i).re)
    (j : Fin 4) (D : ℂ) (u v : ℝ) (hu : r ≤ u) (hv : r ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.uIcc u v, ∀ t : ℝ,
      ‖filled χ f s j D ((x : ℂ)+(t : ℂ)*I)‖ ≤ C/(1+|t|)^2 := by
  obtain ⟨B,hB,hM⟩ := MellinContourShift.exists_mellin_update_decay hf ha hsupp s j u v 10
  obtain ⟨G,hG,hH⟩ := PrincipalCoarseGrowth.exists_regularized_update_bound hq χ hχ hr s hs j u v hu hv
  let C : ℝ := B*G/‖D‖
  have hC : 0 ≤ C := by positivity
  refine ⟨C+1,by positivity,?_⟩
  intro x hx t
  rw [filled,norm_div,norm_mul]
  calc
    _ ≤ ((B/(1+|t|)^10)*(G*(1+|t|)^8))/‖D‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul (hM x hx t) (hH x hx t) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = C/(1+|t|)^2 := by
      dsimp [C]
      have ht : (1+|t|) ≠ 0 := by positivity
      field_simp
    _ ≤ (C+1)/(1+|t|)^2 := by gcongr; linarith

def shifted (χ : DirichletCharacter ℂ q) (f : Space 4 → ℂ) (s : Fin 4 → ℂ)
    (j : Fin 4) (D : ℂ) (z : ℂ) : ℂ := filled χ f s j D (z+1)

/-- The actual pole-removed Mellin principal function is holomorphic on the shifted rectangle. -/
theorem differentiableOn_shifted (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1-c ≤ (s i).re) (j : Fin 4) (D : ℂ) :
    DifferentiableOn ℂ (shifted χ f s j D) {z | z.re ∈ uIcc (-c) c} := by
  intro z hz
  have hreal : ∀ i, 1/2 < (Function.update s j (z+1) i).re := by
    intro i
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self,Complex.add_re,Complex.one_re]
      have hlo : -c ≤ z.re := by simpa [min_eq_left (by linarith : -c ≤ c)] using hz.1
      linarith
    · simp only [Function.update_of_ne hij]
      linarith [hs i]
  exact ((differentiableAt_filled hq χ hχ hf.continuous ha hsupp s j D (z+1) hreal).comp z
    (differentiableAt_id.add_const 1)).differentiableWithinAt

/-- The actual shifted numerator has an inverse-square bound uniform along the rectangle. -/
theorem exists_shifted_majorant (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1-c ≤ (s i).re) (j : Fin 4) (D : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ uIcc (-c) c, ∀ t : ℝ,
      ‖shifted χ f s j D ((x : ℂ)+(t : ℂ)*I)‖ ≤ C/(1+|t|)^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_filled_majorant hq χ hχ hf ha hsupp
    (r := 1-c) (by linarith) s hs j D (1-c) (1+c) le_rfl (by linarith)
  refine ⟨C,hC,?_⟩
  intro x hx t
  have hxx : x+1 ∈ uIcc (1-c) (1+c) := by
    have hlo : -c ≤ x := by simpa [min_eq_left (by linarith : -c ≤ c)] using hx.1
    have hhi : x ≤ c := by simpa [max_eq_right (by linarith : -c ≤ c)] using hx.2
    exact mem_uIcc.mpr (.inl ⟨by linarith,by linarith⟩)
  have he : ((x : ℂ)+(t : ℂ)*I)+1 = ((x+1 : ℝ):ℂ)+(t : ℂ)*I := by push_cast; ring
  simpa only [shifted,he] using hbound (x+1) hxx t

/-- Exact coordinate residue formula with the genuine principal numerator and a fixed residual denominator. -/
theorem vertical_residue (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hsupp : Function.support f ⊆ box a b)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1-c ≤ (s i).re) (j : Fin 4) (D : ℂ) :
    (∫ t : ℝ, filled χ f s j D (((1+c : ℝ):ℂ)+(t : ℂ)*I)/((c : ℂ)+(t : ℂ)*I)) -
    (∫ t : ℝ, filled χ f s j D (((1-c : ℝ):ℂ)+(t : ℂ)*I)/(-(c : ℂ)+(t : ℂ)*I)) =
      (2*π : ℂ)*filled χ f s j D 1 := by
  have hd := differentiableOn_shifted hq χ hχ hf ha hsupp hc hc' s hs j D
  obtain ⟨C,hC,hbound⟩ := exists_shifted_majorant hq χ hχ hf ha hsupp hc hc' s hs j D
  have h := VerticalPoleMajorant.residue_formula (shifted χ f s j D) c hc hd C hC.le hbound
  unfold VerticalContour.verticalIntegral shifted at h
  have hp (t : ℝ) : ((c : ℂ)+(t : ℂ)*I)+1 = ((1+c : ℝ):ℂ)+(t : ℂ)*I := by push_cast; ring
  have hn (t : ℝ) : (((-c : ℝ):ℂ)+(t : ℂ)*I)+1 = ((1-c : ℝ):ℂ)+(t : ℂ)*I := by push_cast; ring
  simp_rw [hp,hn] at h
  simpa only [zero_add,Complex.ofReal_neg] using h

end DirichletWeylBound.StratumPole
