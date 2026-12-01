module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteCells
open Classical Complex AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspMellinSeries AllCuspPositiveLift AllCuspCellCode
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual double classes with a specified positive integral lower-left entry. -/
def Fiber (i j : SingularCusp χ) (c : ℕ+) := {d : Classes χ i j // modulus χ i j d=c}

/-- The genuine finite unit/width residue code in a fixed c-cell. -/
def fiberCode (i j : SingularCusp χ) (c : ℕ+) (d : Fiber χ i j c) :
    (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i) :=
  d.property ▸ (code χ i j d.val).2

lemma fiberCode_spec (i j : SingularCusp χ) (c : ℕ+) (d : Fiber χ i j c) :
    (Sigma.mk c (fiberCode χ i j c d) : Code χ i j)=code χ i j d.val := by
  rcases d with ⟨d,hd⟩
  subst c
  rfl

lemma fiberCode_injective (i j : SingularCusp χ) (c : ℕ+) :
    Function.Injective (fiberCode χ i j c) := by
  intro d e h
  apply Subtype.ext
  apply code_injective χ i j
  rw [←fiberCode_spec χ i j c d,←fiberCode_spec χ i j c e,h]

instance fiberFintype (i j : SingularCusp χ) (c : ℕ+) : Fintype (Fiber χ i j c) :=
  Fintype.ofInjective (fiberCode χ i j c) (fiberCode_injective χ i j c)

lemma card_fiber_le (i j : SingularCusp χ) (c : ℕ+) :
    Fintype.card (Fiber χ i j c) ≤ (c:ℕ).totient*((width χ j:ℕ)*(width χ i:ℕ)) := by
  simpa only [Fintype.card_prod,ZMod.card_units_eq_totient,ZMod.card] using
    Fintype.card_le_of_injective (fiberCode χ i j c) (fiberCode_injective χ i j c)

/-- Actual finite arithmetic character sum over the genuine c-cell. -/
def cellSum (i j : SingularCusp χ) (c : ℕ+) : ℂ :=
  ∑ d : Fiber χ i j c, EffectiveNebentypus.character χ (representative χ i j d.val).val

lemma cellSum_eq_actual_character (i j : SingularCusp χ) (c : ℕ+) :
    cellSum χ i j c=∑ d : Fiber χ i j c,
      (χ⁻¹ ((positiveLift χ i j d.val).val 1 1 : ZMod q))^2 := by
  apply Finset.sum_congr rfl
  intro d hd
  rw [←positiveLift_projection,EffectiveNebentypus.character_projection,KloostermanCosets.nebentypus_apply]

lemma norm_cellSum_le (i j : SingularCusp χ) (c : ℕ+) :
    ‖cellSum χ i j c‖ ≤ (c:ℕ).totient*((width χ j:ℝ)*(width χ i:ℝ)) := by
  calc
    ‖cellSum χ i j c‖ ≤ ∑ d : Fiber χ i j c,
        ‖EffectiveNebentypus.character χ (representative χ i j d.val).val‖ := norm_sum_le _ _
    _ = (Fintype.card (Fiber χ i j c):ℝ) := by simp only [EffectiveNebentypus.norm_character,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := by exact_mod_cast card_fiber_le χ i j c

/-- The exact positive product of cusp-width square roots. -/
def scale (i j : SingularCusp χ) : ℝ :=
  Real.sqrt (width χ j:ℝ)*Real.sqrt (width χ i:ℝ)

lemma scale_pos (i j : SingularCusp χ) : 0 < scale χ i j := by
  unfold scale
  apply mul_pos <;> apply Real.sqrt_pos.mpr <;> exact_mod_cast (width χ _).property

lemma lowerLeft_fiber (i j : SingularCusp χ) (c : ℕ+) (d : Fiber χ i j c) :
    |lowerLeft χ i j d.val|=scale χ i j*(c:ℝ) := by
  rw [lowerLeft_abs]
  change scale χ i j*(modulus χ i j d.val:ℝ)=_
  rw [d.property]

lemma fiber_coefficient_sum (i j : SingularCusp χ) (c : ℕ+) (s : ℂ) :
    (∑' d : Fiber χ i j c,coefficient χ i j s d.val)=
      cellSum χ i j c*((scale χ i j*(c:ℝ):ℝ):ℂ)^(-(2*s)) := by
  rw [tsum_fintype]
  simp only [coefficient,lowerLeft_fiber]
  rw [←Finset.sum_mul]
  rfl

/-- Grouping the genuine absolutely convergent series by the positive integral c parameter. -/
lemma series_eq_cells (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    (∑' d,coefficient χ i j s d)=
      ∑' c : ℕ+,cellSum χ i j c*((scale χ i j*(c:ℝ):ℝ):ℂ)^(-(2*s)) := by
  have H := (summable_coefficient χ i j hs).hasSum.tsum_fiberwise (modulus χ i j)
  change HasSum (fun c : ℕ+=>∑' d : Fiber χ i j c,coefficient χ i j s d.val)
    (∑' d,coefficient χ i j s d) at H
  simpa only [fiber_coefficient_sum] using H.tsum_eq.symm

lemma series_eq_scaled_cells (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    (∑' d,coefficient χ i j s d)=
      (scale χ i j:ℂ)^(-(2*s))*∑' c : ℕ+,cellSum χ i j c*(c:ℂ)^(-(2*s)) := by
  rw [series_eq_cells χ i j hs,←tsum_mul_left]
  apply tsum_congr
  intro c
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (scale_pos χ i j).le (by positivity)]
  push_cast
  ring

/-- The full matrix entry is the genuine finite c-cell Dirichlet series with exact width scaling. -/
lemma scattering_eq_cells (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    scattering χ i j s=(Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)/Gamma s *
      ((scale χ i j:ℂ)^(-(2*s))*∑' c : ℕ+,cellSum χ i j c*(c:ℂ)^(-(2*s))) := by
  rw [scattering,series_eq_scaled_cells χ i j hs]

end DirichletWeylBound.AllCuspFiniteCells
