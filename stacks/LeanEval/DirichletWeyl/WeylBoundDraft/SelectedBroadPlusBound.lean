module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedBroadPlusContourReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalContourFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedBroadPlusBound
open Real PhysicalProfileDyadic

/-- The entire original broad PLUS H family satisfies the short-interval main bound.
The true contour radius is chosen internally; small-U, principal, nonprincipal, all tails
and the original finiteNEW/broad boundary errors have all been included. -/
theorem exists_power_width_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (ε : ℝ) (hε : 0<ε) (M : ℕ) (hM : 182≤M) :
    ∃δmax : ℝ,0<δmax ∧ δmax≤1/2 ∧
    ∀δ γ : ℝ,0<δ → δ≤δmax → 0<γ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀T : ℝ,64*Real.pi*(q:ℝ)^γ≤T →
    ‖AdmissibleShortBroadHReplacement.broad χ false T (T^δ) M‖≤C*T^δ*T*((q:ℝ)*T)^ε := by
  obtain ⟨θ,B,hθ,_,hB,hb⟩ := SelectedBroadPlusContourReduction.exists_bound hA hprime ε hε M hM
  obtain ⟨hc,hc2⟩ := PrincipalContourChoice.left_bounds (by positivity : 0<ε/2)
  obtain ⟨τ,hτ,E,hE,he⟩ := SelectedPrincipalContourFamily.exists_bound
    (PrincipalContourChoice.left (ε/2)) B θ 0 hc hc2 (by linarith) hθ
  refine ⟨min (min (1/2) (ε/44)) (θ/2),lt_min (lt_min (by norm_num) (by positivity)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro δ γ hδ hδmax hγ
  have hδe : δ≤min (1/2) (ε/44) := hδmax.trans (min_le_left _ _)
  have hδθ : δ≤θ/2 := hδmax.trans (min_le_right _ _)
  obtain ⟨C,hC,hc⟩ := hb δ γ hδ hδe hγ
  refine ⟨C+E,by positivity,?_⟩
  intro q iq hq χ hχ T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hQ1 : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  have hΔ : 1≤T^δ := Real.one_le_rpow hT1 hδ.le
  have hδhalf : δ≤1/2 := hδe.trans (min_le_left _ _)
  have hsq : (T^δ)^2≤T := by
    rw [←Real.rpow_mul_natCast hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ*(2:ℝ)≤1)).trans_eq (Real.rpow_one T)
  obtain ⟨K,hK⟩ := PhysicalProfileDyadic.exists_cutoff
    (fun i=>2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))
  have hmain := hc q hq χ hχ T K hT hK (SelectedPrincipalContourFamily.radius q T τ)
    (SelectedPrincipalContourFamily.radius_nonneg q T τ)
  have herr := he q hq χ hχ T (T^δ) M K hT64 hΔ hsq
    (Real.rpow_le_rpow_of_exponent_le hT1 hδθ)
  simp only [neg_zero,Real.rpow_zero,mul_one] at herr
  have hscale : 1≤T^δ*T*((q:ℝ)*T)^ε := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hΔ hT1) (Real.one_le_rpow hQ1 hε.le)
  have herr' : ‖SelectedPrincipalDecomposition.contour χ T (T^δ) θ M K
      (PrincipalContourChoice.left (ε/2)) (SelectedPrincipalContourFamily.radius q T τ) B‖≤
        E*T^δ*T*((q:ℝ)*T)^ε := by
    calc
      _ ≤ E := herr
      _ = E*1 := by ring
      _ ≤ E*(T^δ*T*((q:ℝ)*T)^ε) := mul_le_mul_of_nonneg_left hscale hE.le
      _ = _ := by ring
  have hid : ∀a b : ℂ,a=(a-b)+b := by intros;ring
  rw [hid (AdmissibleShortBroadHReplacement.broad χ false T (T^δ) M) (SelectedPrincipalDecomposition.contour χ T (T^δ) θ M K
    (PrincipalContourChoice.left (ε/2)) (SelectedPrincipalContourFamily.radius q T τ) B)]
  exact ((norm_add_le _ _).trans (add_le_add hmain herr')).trans_eq (by ring)

/-- The extra true width is absorbed into the requested arbitrarily small height loss,
uniformly for every sufficiently small positive width. This is the literal PLUS family. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (η : ℝ) (hη : 0<η) (M : ℕ) (hM : 182≤M) :
    ∃δmax : ℝ,0<δmax ∧ δmax≤1/2 ∧
    ∀δ γ : ℝ,0<δ → δ≤δmax → 0<γ → ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀T : ℝ,64*Real.pi*(q:ℝ)^γ≤T →
    ‖AdmissibleShortBroadHReplacement.broad χ false T (T^δ) M‖≤C*(q:ℝ)^η*T^(1+η) := by
  obtain ⟨δmax,hmax,hhalf,hb⟩ := exists_power_width_bound hA hprime (η/2) (by positivity) M hM
  refine ⟨min δmax (η/2),lt_min hmax (by positivity),(min_le_left _ _).trans hhalf,?_⟩
  intro δ γ hδ hδmax hγ
  obtain ⟨C,hC,hc⟩ := hb δ γ hδ (hδmax.trans (min_le_left _ _)) hγ
  refine ⟨C,hC,?_⟩
  intro q iq hq χ hχ T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hδe : δ≤η/2 := hδmax.trans (min_le_right _ _)
  have hpow : T^δ*T*((q:ℝ)*T)^(η/2)≤(q:ℝ)^η*T^(1+η) := by
    rw [Real.mul_rpow (by positivity : (0:ℝ)≤q) hT0.le]
    calc
      _ = (q:ℝ)^(η/2)*(T^δ*T*T^(η/2)) := by ring
      _ = (q:ℝ)^(η/2)*T^(δ+1+η/2) := by
        rw [Real.rpow_add hT0,Real.rpow_add hT0,Real.rpow_one]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) (by positivity) (by positivity)
  calc
    _ ≤ C*T^δ*T*((q:ℝ)*T)^(η/2) := hc q hq χ hχ T hT
    _ = C*(T^δ*T*((q:ℝ)*T)^(η/2)) := by ring
    _ ≤ C*((q:ℝ)^η*T^(1+η)) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = _ := by ring

end DirichletWeylBound.SelectedBroadPlusBound
