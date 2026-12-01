module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHHalfNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHSupportGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real
namespace DirichletWeylBound.SinhHScaleBounds
open PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized SinhHSupportGeometry

def constant : ℝ := 1+32*Real.cosh 1
lemma constant_one : 1≤constant := by unfold constant;linarith [Real.cosh_pos (1:ℝ)]
lemma constant_pos : 0<constant := lt_of_lt_of_le zero_lt_one constant_one

lemma stationary_bounds {σ r : ℝ}{v : DyadicTailSummation.Index}{e : Signs}{k : Index 4}
    (hr : 0<r)(hr1 : r≤1/2)(ha : active σ v.2 e (scales k) r)(i : Fin 3) :
    0<stationary σ v.2 e (scales k) i ∧ stationary σ v.2 e (scales k) i≤constant := by
  have h := (parameter_bounds ha i).2
  have hu : stationary σ v.2 e (scales k) i≤(32*Real.cosh 1)*r := (div_le_iff₀ hr).mp h
  refine ⟨stationary_pos hr ha i,hu.trans ?_⟩
  unfold constant
  nlinarith only [hr1,Real.cosh_pos (1:ℝ)]

lemma scales_le {q : ℕ}[NeZero q]{T σ r : ℝ}{v : DyadicTailSummation.Index}
    {e : Signs}{k : Index 4}(hT : 64*Real.pi≤T)(hσ : σ^2=1)(hr : 0<r)(hr1 : r≤1/2)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))(ha : active σ v.2 e (scales k) r)
    (hX : T/(64*Real.pi)≤center q v.2 (scales k))(i : Fin 4) :
    scales k i≤constant*((q:ℝ)*T)^5 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hH := AdmissibleShortSmallXCount.volume_bound hQ hv
  change TriplePhaseStationaryDyadic.heightScale v.2≤((q:ℝ)*T)^5 at hH
  have hs := fun j=>stationary_bounds hr hr1 ha j
  have hcoord (j : Fin 3) : scales k j.castSucc≤constant*((q:ℝ)*T)^5 := by
    rw [SelectedCoreStationary.coordinate_eq hσ v.2 e (scales k) (scales_pos k) (fun j=>(hs j).1) j]
    calc
      _ ≤ stationary σ v.2 e (scales k) j*TriplePhaseStationaryDyadic.heightScale v.2 :=
        div_le_self (mul_nonneg (hs j).1.le (TriplePhaseStationaryDyadic.heightScale_pos _).le)
          (by unfold DyadicPoisson.scales;exact one_le_pow₀ (by norm_num))
      _ ≤ _ := mul_le_mul (hs j).2 hH (TriplePhaseStationaryDyadic.heightScale_pos _).le constant_pos.le
  have hlast : scales k 3≤constant*((q:ℝ)*T)^5 := by
    have hX1 : 1≤center q v.2 (scales k) := (one_le_div (by positivity : 0<64*Real.pi)).mpr hT |>.trans hX
    have hx := SelectedCoreAmplitude.center_mul (q:=q) v.2 (scales k) (scales_pos k 3)
    have hh : scales k 3≤TriplePhaseStationaryDyadic.heightScale v.2 := by
      calc
        scales k 3≤(q:ℝ)*scales k 3 := le_mul_of_one_le_left (scales_pos k 3).le hq1
        _ ≤ center q v.2 (scales k)*((q:ℝ)*scales k 3) :=
          le_mul_of_one_le_left (mul_nonneg (by exact_mod_cast Nat.zero_le q) (scales_pos k 3).le) hX1
        _ = _ := hx
    exact hh.trans (hH.trans (le_mul_of_one_le_left (by positivity) constant_one))
  fin_cases i
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2
  · exact hlast

lemma product_le {q : ℕ}[NeZero q]{T σ r : ℝ}{v : DyadicTailSummation.Index}
    {e : Signs}{k : Index 4}(hT : 64*Real.pi≤T)(hσ : σ^2=1)(hr : 0<r)(hr1 : r≤1/2)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))(ha : active σ v.2 e (scales k) r)
    (hX : T/(64*Real.pi)≤center q v.2 (scales k)) :
    (∏i,scales k i)≤constant^4*((q:ℝ)*T)^20 := by
  calc
    _ ≤ ∏_i : Fin 4,constant*((q:ℝ)*T)^5 :=
      Finset.prod_le_prod₀ (fun i _=>(scales_pos k i).le) (fun i _=>scales_le hT hσ hr hr1 hv ha hX i)
    _ = _ := by simp;ring

lemma shellProduct_le {σ r : ℝ}{v : DyadicTailSummation.Index}{e : Signs}{k : Index 4}
    (ha : active σ v.2 e (scales k) r) : SinhHHalfNormalization.shellProduct σ v e k r≤constant^3 := by
  have hb (i : Fin 3) : 0≤AdmissibleShortSinhHChart.shellParameters σ v.2 e (scales k) r i ∧
      AdmissibleShortSinhHChart.shellParameters σ v.2 e (scales k) r i≤constant := by
    have h := parameter_bounds ha i
    constructor
    · linarith only [h.1]
    · exact h.2.trans (by unfold constant;linarith)
  unfold SinhHHalfNormalization.shellProduct
  calc
    _ ≤ constant*constant*constant := mul_le_mul
      (mul_le_mul (hb 0).2 (hb 1).2 (hb 1).1 constant_pos.le) (hb 2).2 (hb 2).1 (by positivity [constant_pos])
    _ = _ := by ring

/-- The true shifted physical shell mass has the summable Delta*T*r normalization. -/
theorem exists_bound (ε : ℝ)(hε : 0≤ε)(N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ σ r : ℝ)(v : DyadicTailSummation.Index)
      (e : Signs)(k : Index 4),64*Real.pi≤T → 0≤Δ → σ^2=1 → 0<r → r≤1/2 →
      v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) → active σ v.2 e (scales k) r →
      T/(64*Real.pi)≤center q v.2 (scales k) →
      ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*r*
        (Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/(1+Δ*r/2)^N*(T*r)^ε*
        (∏i,scales k i^(1/2+ε))*(q:ℝ)^(3/2+ε)≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^N*((q:ℝ)*T)^(21*ε) := by
  refine ⟨Real.sqrt (constant^3)/Real.pi*(constant^4)^ε,by positivity [constant_pos],?_⟩
  intro q _ χ T Δ σ r v e k hT hΔ hσ hr hr1 hv ha hX
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hQ : 0<(q:ℝ)*T := mul_pos hq hT0
  have hP : 0<(∏i,scales k i) := Finset.prod_pos (fun i _=>scales_pos k i)
  have hqr : (q:ℝ)*(T*r)≤(q:ℝ)*T := mul_le_mul_of_nonneg_left (by nlinarith only [hr1,hT0]) hq.le
  have hbase : (∏i,scales k i)*(q:ℝ)*(T*r)≤constant^4*((q:ℝ)*T)^21 := by
    calc
      _ = (∏i,scales k i)*((q:ℝ)*(T*r)) := by ring
      _ ≤ (constant^4*((q:ℝ)*T)^20)*((q:ℝ)*T) :=
        mul_le_mul (product_le hT hσ hr hr1 hv ha hX) hqr (by positivity) (by positivity [constant_pos])
      _ = _ := by ring
  have hpow := Real.rpow_le_rpow (by positivity : 0≤(∏i,scales k i)*(q:ℝ)*(T*r)) hbase hε
  rw [Real.mul_rpow (by positivity : 0≤constant^4) (by positivity),←Real.rpow_natCast_mul hQ.le 21 ε] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  rw [SinhHHalfNormalization.shifted_mass χ hT0 hΔ hσ hr v e k (stationary_pos hr ha)]
  calc
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/Real.pi/(1+Δ*r/2)^N*
      Real.sqrt (constant^3)*((constant^4)^ε*((q:ℝ)*T)^(21*ε)) := by
        gcongr
        exact shellProduct_le ha
    _ = _ := by ring

end DirichletWeylBound.SinhHScaleBounds
