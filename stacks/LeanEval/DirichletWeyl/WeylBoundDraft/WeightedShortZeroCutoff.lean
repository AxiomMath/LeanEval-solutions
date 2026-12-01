module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEZeroNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortZeroWidthScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSelected

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortZeroCutoff
open Complex AdmissibleShortHFullFamily

/-- Actual original zero residual at any fixed cutoff, with the exact selected/complement split. -/
theorem residual_width (M : ℕ) (η δ ε : ℝ) (hη : 0<η) (hδ : 0<δ) (hε : 0<ε) (hεcap : ε≤1/2)
    (A : ℝ) (hA : 0≤A)
    (hselected : ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T : ℝ,32≤T → ∀b : Bool,
      ‖AdmissibleShortZeroFamily.family χ b T (T^ε) (AdmissibleShortZeroOutside.selected q T M)
        (FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ))‖≤A*(q:ℝ)^η*T^(1+η)) :
    ∃C K : ℝ,0≤C ∧ 1≤K ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,K*(q:ℝ)^δ≤T →
      ∀b : Bool,‖zeroResidual χ b T (T^ε) M‖≤C*(q:ℝ)^η*T^(1+η) := by
  obtain ⟨B,hB,hb⟩ := AdmissibleShortZeroOutside.exists_bound δ ε hδ hε M 1 (by norm_num)
  refine ⟨A+B,32,by positivity,by norm_num,?_⟩
  intro q inst hq χ hχ T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  obtain ⟨hT32,hT1,hQ,hcut⟩ := ShortZeroWidthScale.threshold hq1 hδ hT
  obtain ⟨hΔ,hΔT,hΔsq⟩ := ShortZeroWidthScale.width_bounds hT1 hε hεcap
  have herr := ShortZeroWidthScale.error_le_target hq1 hT1 hη
  have hraw (b : Bool) : ‖zeroResidual χ b T (T^ε) M‖≤(A+B)*(q:ℝ)^η*T^(1+η) := by
    rw [AdmissibleShortZeroFamily.actual_decomposition χ b T (T^ε) M
      (AdmissibleShortZeroOutside.selected q T M) (fun v _=>AdmissibleShortZeroOutside.selected_subset q T M v)]
    calc
      _ ≤ ‖AdmissibleShortZeroFamily.family χ b T (T^ε) (AdmissibleShortZeroOutside.selected q T M)
            (FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ))‖+
          ‖AdmissibleShortZeroFamily.outside χ b T (T^ε) M (AdmissibleShortZeroOutside.selected q T M)‖ := norm_add_le _ _
      _ ≤ A*(q:ℝ)^η*T^(1+η)+B*((q:ℝ)*T)^(-1:ℝ) :=
        add_le_add (hselected q hq χ hχ T hT32 b) (hb q χ T (T^ε) hT1 hQ hcut le_rfl hΔsq b)
      _ ≤ A*(q:ℝ)^η*T^(1+η)+B*((q:ℝ)^η*T^(1+η)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hB.le)
      _ = _ := by ring
  exact hraw

/-- For any fixed cutoff M, the full two-sign zero contribution is bounded at every
sufficiently small fixed width. The cap is chosen before the width, and constants before q,T. -/
theorem below_cap (M : ℕ) (η δ cap : ℝ) (hη : 0<η) (hδ : 0<δ) (hcap : 0<cap) :
    ∃εmax : ℝ,0<εmax ∧ εmax≤cap ∧ εmax≤1/2 ∧ ∀ε : ℝ,0<ε → ε≤εmax →
      ∃C K : ℝ,0≤C ∧ 1≤K ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
        ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,K*(q:ℝ)^δ≤T →
        (∑b : Bool,‖WeightedShortAFEOffDiagonalTails.zeroPart T (T^ε) χ b M‖)≤C*(q:ℝ)^η*T^(1+η) := by
  obtain ⟨em,A,hem,hem2,hA,hb⟩ := AdmissibleShortZeroSelected.exists_bound η hη M
  refine ⟨min em cap,lt_min hem hcap,min_le_right _ _,(min_le_left _ _).trans hem2,?_⟩
  intro ε hε he
  obtain ⟨C,K,hC,hK,hc⟩ := residual_width M η δ ε hη hδ hε (he.trans ((min_le_left _ _).trans hem2)) A hA.le
    (fun q _ hq χ hχ T hT b=>hb ε hε (he.trans (min_le_left _ _)) q hq χ hχ b T hT _)
  refine ⟨(3/Real.pi)*C,K,by positivity,hK,?_⟩
  intro q inst hq χ hχ T hT
  exact (WeightedShortAFEZeroNormalization.sum_norm_le T (T^ε) χ M (hc q hq χ hχ T hT)).trans_eq (by ring)

end DirichletWeylBound.WeightedShortZeroCutoff
