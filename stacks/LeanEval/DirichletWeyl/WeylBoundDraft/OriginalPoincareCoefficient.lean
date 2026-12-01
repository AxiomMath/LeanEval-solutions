module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareParseval
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierConjugation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPoincareCoefficient
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode PoincareUnfolding
open HyperbolicQuotient PoincareDomainL2
open scoped ComplexConjugate
variable {q : ℕ}

/-- The actual original L² representative pairs integrably with the compact vertical Poincare seed. -/
lemma seed_pair_integrable (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    IntegrableOn (seedPair n φ (representative χ F)) cuspStrip := by
  have hK := isCompact_compactStrip (b:=b) ha
  have hc := PoincareSeries.continuous_seed n φ hφ
  have hp : MemLp (PoincareSeries.seed n φ) 2 (volume.restrict (compactStrip a b)) := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact ContinuousOn.integrableOn_compact hK (hc.norm.pow 2).continuousOn
  have hf := CompactOrbitL2.memLp_compact χ F (compactStrip a b) hK
  have hi : IntegrableOn (seedPair n φ (representative χ F)) (compactStrip a b) := hp.integrable_mul hf.star
  apply hi.of_forall_sdiff_eq_zero measurableSet_cuspStrip
  intro z hz
  have hp : φ z.im=0 := by
    by_contra hn
    exact hz.2 ⟨⟨hz.1.1,hz.1.2.le⟩,hs hn⟩
  simp only [seedPair,PoincareSeries.seed,hp,mul_zero,zero_mul]

/-- Unfolding applies to every original quotient L² vector, with no smoothness premise. -/
theorem inner_unfold (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    inner ℂ F (value χ n φ hφ ha hs)=
      ∫y in Set.Ioi (0:ℝ),∫x : ℝ in 0..1,coordinateSeedPair n φ (representative χ F) x y := by
  have hf : IsAutomorphic χ (representative χ F) := by
    intro g z
    have h := representative_automorphic χ F (gamma0Projection q g) z
    simpa only [gamma0Projection_smul,EffectiveNebentypus.character_projection] using h
  rw [L2.inner_def]
  calc
    _ = ∫z in gamma0Domain q,PoincareSeries.series χ n φ z*conj (representative χ F z) := by
      apply integral_congr_ae
      filter_upwards [value_ae χ n φ hφ ha hs,representative_ae_domain χ F] with z hn hf
      rw [RCLike.inner_apply,hn,hf]
    _ = _ := poincare_unfold_coordinates χ n φ _ hf (seed_pair_integrable χ F n φ hφ ha hs)

variable [NeZero q]

/-- The original scaling at infinity has width one and is literally the identity matrix. -/
lemma scaling_one : CuspScaling.scaling q (1 : KloostermanCosets.SL2)=1 := by
  have hw : CuspWidthArithmetic.width q (1 : KloostermanCosets.SL2)=1 := by
    simp [CuspWidthArithmetic.width_formula]
    exact Nat.div_self (NeZero.pos q)
  have hd : CuspScaling.dilation q (1 : KloostermanCosets.SL2)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CuspScaling.dilation,hw]
  simp [CuspScaling.scaling,hd]

/-- Exact sign and normalization: the positive seed pairs with the conjugate negative Fourier mode. -/
lemma coordinate_mode (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (n : ℤ) (φ : ℝ → ℂ) (y : ℝ) :
    (∫x : ℝ in 0..1,coordinateSeedPair n φ (representative χ F) x y)=
      φ y/(y:ℂ)^2*conj (CuspFourierMode.mode χ F 1 n y) := by
  have he := CuspFourierConjugation.conjugateMode_eq χ F 1 n y
  rw [scaling_one] at he
  simp only [one_smul] at he
  rw [← he,CuspFourierPairing.conjugateMode,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold coordinateSeedPair CuspFourierPhase.phase CuspFourierPhase.frequency
  ring

/-- The actual vertical Fourier pairing is absolutely integrable on all positive heights. -/
lemma integrable_mode_pair (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    IntegrableOn (fun y => φ y/(y:ℂ)^2*conj (CuspFourierMode.mode χ F 1 n y)) (Set.Ioi (0:ℝ)) := by
  have hw : ContinuousOn (fun y : ℝ => φ y/(y:ℂ)^2) (Set.Icc a (max a b)) := by
    apply hφ.continuousOn.div (by fun_prop)
    intro y hy
    exact pow_ne_zero _ (by exact_mod_cast (ha.trans_le hy.1).ne')
  have hm : MemLp (fun y : ℝ => φ y/(y:ℂ)^2) 2 (volume.restrict (Set.Icc a (max a b))) := by
    apply (memLp_two_iff_integrable_sq_norm (hw.aestronglyMeasurable measurableSet_Icc)).mpr
    exact ContinuousOn.integrableOn_compact isCompact_Icc (hw.norm.pow 2)
  have hf := CuspFourierMode.memLp_mode χ F 1 n ha (le_max_left a b)
  have hi : IntegrableOn (fun y => φ y/(y:ℂ)^2*conj (CuspFourierMode.mode χ F 1 n y))
      (Set.Icc a (max a b)) := hm.integrable_mul hf.star
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro y hy
  have hz : φ y=0 := by
    by_contra hn
    exact hy.2 ⟨(hs hn).1,(hs hn).2.trans (le_max_right a b)⟩
  simp only [hz,zero_div,zero_mul]

/-- The coefficient is the literal original negative-phase mode integral, valid for all L² vectors. -/
theorem inner_eq_mode (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    inner ℂ F (value χ n φ hφ ha hs)=
      ∫y in Set.Ioi (0:ℝ),φ y/(y:ℂ)^2*conj (CuspFourierMode.mode χ F 1 n y) := by
  rw [inner_unfold χ F n φ hφ ha hs]
  simp only [coordinate_mode]

/-- In particular every actual cuspidal eigenbasis coefficient unfolds without assumed regularity. -/
theorem coefficient_eq_mode (χ : DirichletCharacter ℂ q) {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (i : ι)
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    OriginalPoincareParseval.coefficient χ e (value χ n φ hφ ha hs) i=
      ∫y in Set.Ioi (0:ℝ),φ y/(y:ℂ)^2*conj (CuspFourierMode.mode χ (e i).val 1 n y) :=
  inner_eq_mode χ (e i).val n φ hφ ha hs

end DirichletWeylBound.OriginalPoincareCoefficient
