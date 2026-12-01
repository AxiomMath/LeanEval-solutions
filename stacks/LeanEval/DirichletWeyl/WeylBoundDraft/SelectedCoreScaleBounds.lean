module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreStationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreScaleBounds
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

/-- A fixed geometric constant, independent of conductor, width and both truncation indices. -/
def constant : ℝ := 1+16*Real.cosh (1/4)
lemma constant_one : 1≤constant := by unfold constant;linarith [Real.cosh_pos (1/4:ℝ)]
lemma constant_pos : 0<constant := lt_of_lt_of_le zero_lt_one constant_one

lemma stationary_bounds {q K : ℕ} {T σ : ℝ} {v : DyadicTailSummation.Index}
    {e : HOctantPoisson.Signs} {k : Index 4}
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (i : Fin 3) :
    0<stationary σ v.2 e (scales k) i ∧ stationary σ v.2 e (scales k) i≤constant := by
  have h := (AdmissibleShortRetainedHSelection.mem_selected.mp hk).2
  have hi : 1/16≤stationary σ v.2 e (scales k) i ∧
      stationary σ v.2 e (scales k) i≤16*Real.cosh (1/4) := by
    simpa only [StationaryCompactFrequency.baseBox,Set.mem_Icc,Pi.le_def,
      show (8:ℝ)*2=16 by norm_num] using And.intro (h.1 i) (h.2 i)
  exact ⟨lt_of_lt_of_le (by norm_num) hi.1,hi.2.trans (by unfold constant;linarith)⟩

/-- Every genuine selected frequency, including the modulus coordinate, is bounded using
stationarity and the original spatial volume, independently of K and the broad cutoff M. -/
lemma scales_le {q : ℕ} [NeZero q] {K : ℕ} {T σ : ℝ} {v : DyadicTailSummation.Index}
    {e : HOctantPoisson.Signs} {k : Index 4} (hT : 64*Real.pi≤T) (hσ : σ^2=1)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (i : Fin 4) :
    scales k i≤constant*((q:ℝ)*T)^5 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hH := AdmissibleShortSmallXCount.volume_bound hQ hv
  change TriplePhaseStationaryDyadic.heightScale v.2≤((q:ℝ)*T)^5 at hH
  have ha := fun j=>stationary_bounds hk j
  have hcoord (j : Fin 3) : scales k j.castSucc≤constant*((q:ℝ)*T)^5 := by
    rw [SelectedCoreStationary.coordinate_eq hσ v.2 e (scales k) (scales_pos k) (fun j=>(ha j).1) j]
    calc
      _ ≤ stationary σ v.2 e (scales k) j*TriplePhaseStationaryDyadic.heightScale v.2 :=
        div_le_self (mul_nonneg (ha j).1.le (TriplePhaseStationaryDyadic.heightScale_pos _).le) (by unfold DyadicPoisson.scales;exact one_le_pow₀ (by norm_num))
      _ ≤ _ := mul_le_mul (ha j).2 hH (TriplePhaseStationaryDyadic.heightScale_pos _).le constant_pos.le
  have hlast : scales k 3≤constant*((q:ℝ)*T)^5 := by
    have hX : 2≤center q v.2 (scales k) :=
      (show (2:ℝ)≤T/(32*Real.pi) from (le_div_iff₀ (by positivity)).mpr (by nlinarith)).trans
        (AdmissibleShortRetainedHGeometry.center_lower hk)
    have hx := SelectedCoreAmplitude.center_mul (q:=q) v.2 (scales k) (scales_pos k 3)
    have hsmall : scales k 3≤TriplePhaseStationaryDyadic.heightScale v.2 := by
      calc
        scales k 3≤(q:ℝ)*scales k 3 := le_mul_of_one_le_left (scales_pos k 3).le hq1
        _ ≤ center q v.2 (scales k)*((q:ℝ)*scales k 3) :=
          le_mul_of_one_le_left (mul_nonneg (by exact_mod_cast Nat.zero_le q) (scales_pos k 3).le) (by linarith)
        _ = _ := hx
    exact hsmall.trans (hH.trans (le_mul_of_one_le_left (by positivity) constant_one))
  fin_cases i
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2
  · exact hlast

end DirichletWeylBound.SelectedCoreScaleBounds
