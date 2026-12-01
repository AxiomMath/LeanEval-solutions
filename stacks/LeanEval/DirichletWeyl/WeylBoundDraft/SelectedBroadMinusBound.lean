module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadMinusResonance
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhBroadComplement
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhBroadPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedWidthFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedWidthScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadBounded
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearFamilyBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedBroadMinusBound
open Complex Real PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSinhBroadPhysical

/-- The entire original broad MINUS family minus its literal nearzero family has
size T*Q^E above an explicit original-radius threshold. No frequency projection
or additional radius relation is imposed. -/
theorem exists_near_reduction {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (γ η E : ℝ)(hγ : 0<γ)(hη : 0<η)(hE : 0<E)(M : ℕ) :
    ∃δ₀ R₀ : ℝ,0<δ₀ ∧ δ₀≤1/2 ∧ 4≤R₀ ∧ ∀δ : ℝ,0<δ → δ≤δ₀ →
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,∀K : ℕ,
    64*Real.pi*(q:ℝ)^γ≤T → R₀≤((q:ℝ)*T)^η →
    (∀i,4*(2*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1))≤(2:ℝ)^K) →
    ‖AdmissibleShortBroadHReplacement.broad χ true T (T^δ) M-
      familyPiece χ T (T^δ) (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 0‖≤
      C*T*((q:ℝ)*T)^E := by
  obtain ⟨δ₀,R₀,hδ₀,hhalf,hR₀,hret⟩ := SinhRetainedWidthFamily.exists_power_bound hA hprime γ η E hγ hη hE M
  obtain ⟨Z,hZ,hz⟩ := AdmissibleShortSinhBroadComplement.exists_rapid_bound η 0 hη M
  refine ⟨δ₀,R₀,hδ₀,hhalf,hR₀,?_⟩
  intro δ hδ hδcap
  obtain ⟨C,hC,hc⟩ := hret δ hδ hδcap
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadMinusResonance.exists_reduction_bound δ γ 0 hδ hγ le_rfl M
  refine ⟨C+D+Z,by positivity,?_⟩
  intro q iq hq χ hχ T K hT hR hK
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT2 : 2≤T := by nlinarith [Real.pi_gt_three]
  have hT1 : 1≤T := by linarith
  have hQ1 : 1≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq1 hT1
  obtain ⟨hΔ,hDT⟩ := SinhRetainedWidthScalar.width hT1 hδ.le (hδcap.trans hhalf)
  have hDT' : T^δ≤T := by nlinarith
  have hr := hc q hq χ hχ T K hT hR hK
  have he := hd q χ hχ T (T^δ) K hT le_rfl hDT hK
  have hcpt := hz q χ T (T^δ) K hT2 hΔ hDT' hK
  simp only [neg_zero,Real.rpow_zero,mul_one] at he hcpt
  rw [family_decomposition χ hχ hΔ hDT' (((q:ℝ)*T)^η) M] at he
  have hid : ∀w x y z : ℂ,w-x=(w-(x+y+z))+y+z := by intros;ring
  rw [hid (AdmissibleShortBroadHReplacement.broad χ true T (T^δ) M) _
    (familyPiece χ T (T^δ) (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 1)
    (familyPiece χ T (T^δ) (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 2)]
  apply ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add he hr)) hcpt)).trans
  have hs : 1≤T*((q:ℝ)*T)^E := one_le_mul_of_one_le_of_one_le hT1 (Real.one_le_rpow hQ1 hE.le)
  nlinarith

/-- The entire literal broad MINUS family has the desired power-width estimate.
The original radius is chosen small enough once, and its bounded complementary
conductor range is covered by the whole-family polynomial bound. -/
theorem exists_power_width_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (E γ : ℝ)(hE : 0<E)(hγ : 0<γ)(M : ℕ) :
    ∃δmax : ℝ,0<δmax ∧ δmax≤1/2 ∧ ∀δ : ℝ,0<δ → δ≤δmax →
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,
    64*Real.pi*(q:ℝ)^γ≤T →
    ‖AdmissibleShortBroadHReplacement.broad χ true T (T^δ) M‖≤C*T^δ*T*((q:ℝ)*T)^E := by
  obtain ⟨a₀,ha₀,hnear⟩ := AdmissibleShortSinhNearFamilyBound.exists_bound hA hprime γ E hγ hE M
  have hden : 0<1+γ⁻¹ := by positivity
  let η : ℝ := min a₀ ((1+γ⁻¹)⁻¹)/2
  have hη : 0<η := div_pos (lt_min ha₀ (inv_pos.mpr hden)) (by norm_num)
  have hηa : η≤a₀ := by dsimp [η];linarith [min_le_left a₀ ((1+γ⁻¹)⁻¹)]
  have hηd : η≤(1+γ⁻¹)⁻¹ := by
    dsimp [η]
    linarith [min_le_right a₀ ((1+γ⁻¹)⁻¹),inv_pos.mpr hden]
  have hwidth : (1+γ⁻¹)*η≤1 :=
    (mul_le_mul_of_nonneg_left hηd hden.le).trans_eq (mul_inv_cancel₀ (ne_of_gt hden))
  obtain ⟨N,hN,hn⟩ := hnear η hη hηa
  obtain ⟨δmax,R₀,hmax,hhalf,hR₀,hred⟩ := exists_near_reduction hA hprime γ η E hγ hη hE M
  obtain ⟨B,hB,hb⟩ := AdmissibleShortBroadBounded.exists_bounded_bound η hη R₀ M
  refine ⟨δmax,hmax,hhalf,?_⟩
  intro δ hδ hδmax
  obtain ⟨C,hC,hc⟩ := hred δ hδ hδmax
  refine ⟨C+N+B,by positivity,?_⟩
  intro q iq hq χ hχ T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ2 : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hQ1 : 1≤(q:ℝ)*T := by linarith
  obtain ⟨hΔ,hDT⟩ := SinhRetainedWidthScalar.width hT1 hδ.le (hδmax.trans hhalf)
  have hs : 1≤T^δ*T*((q:ℝ)*T)^E := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hΔ hT1) (Real.one_le_rpow hQ1 hE.le)
  by_cases hR : R₀≤((q:ℝ)*T)^η
  · obtain ⟨K,hK⟩ := AdmissibleShortBroadPhysicalProfile.exists_cutoff q T M
    have hr := hc q hq χ hχ T K hT hR hK
    have hn' := hn η hη le_rfl hwidth hq χ hχ T (T^δ) K hT hΔ hDT hK
    have hc' : C*T*((q:ℝ)*T)^E≤C*T^δ*T*((q:ℝ)*T)^E := by
      calc
        _ = C*1*T*((q:ℝ)*T)^E := by ring
        _ ≤ _ := by gcongr
    have hid : ∀w x : ℂ,w=(w-x)+x := by intros;ring
    rw [hid (AdmissibleShortBroadHReplacement.broad χ true T (T^δ) M)
      (familyPiece χ T (T^δ) (((q:ℝ)*T)^η) M (AdmissibleShortMinusResonance.middle q T K) 0)]
    apply ((norm_add_le _ _).trans (add_le_add (hr.trans hc') hn')).trans
    nlinarith
  · have ht := hb q χ hχ true T (T^δ) hΔ hDT hQ2 (le_of_not_ge hR)
    apply ht.trans
    nlinarith

/-- The true width is absorbed into an arbitrarily small requested height loss.
This is the full original Boolean MINUS broad family. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (E γ : ℝ)(hE : 0<E)(hγ : 0<γ)(M : ℕ) :
    ∃δmax : ℝ,0<δmax ∧ δmax≤1/2 ∧ ∀δ : ℝ,0<δ → δ≤δmax →
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,
    64*Real.pi*(q:ℝ)^γ≤T →
    ‖AdmissibleShortBroadHReplacement.broad χ true T (T^δ) M‖≤C*(q:ℝ)^E*T^(1+E) := by
  obtain ⟨δmax,hmax,hhalf,hb⟩ := exists_power_width_bound hA hprime (E/2) γ (by positivity) hγ M
  refine ⟨min δmax (E/2),lt_min hmax (by positivity),(min_le_left _ _).trans hhalf,?_⟩
  intro δ hδ hδmax
  obtain ⟨C,hC,hc⟩ := hb δ hδ (hδmax.trans (min_le_left _ _))
  refine ⟨C,hC,?_⟩
  intro q iq hq χ hχ T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hT64 : 64*Real.pi≤T :=
    (le_mul_of_one_le_right (by positivity : 0≤64*Real.pi) (Real.one_le_rpow hq1 hγ.le)).trans hT
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0<T := by linarith
  have hδE : δ≤E/2 := hδmax.trans (min_le_right _ _)
  have hp : T^δ*T*((q:ℝ)*T)^(E/2)≤(q:ℝ)^E*T^(1+E) := by
    rw [Real.mul_rpow (by positivity : (0:ℝ)≤q) hT0.le]
    calc
      _ = (q:ℝ)^(E/2)*(T^δ*T*T^(E/2)) := by ring
      _ = (q:ℝ)^(E/2)*T^(δ+1+E/2) := by
        rw [Real.rpow_add hT0,Real.rpow_add hT0,Real.rpow_one]
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) (by positivity) (by positivity)
  calc
    _ ≤ C*T^δ*T*((q:ℝ)*T)^(E/2) := hc q hq χ hχ T hT
    _ = C*(T^δ*T*((q:ℝ)*T)^(E/2)) := by ring
    _ ≤ C*((q:ℝ)^E*T^(1+E)) := mul_le_mul_of_nonneg_left hp hC.le
    _ = _ := by ring

end DirichletWeylBound.SelectedBroadMinusBound
