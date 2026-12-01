module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhInwardIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhOuterPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhRetainedAssembly
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortSinhNearHProfile
open DyadicRescale NormalizedMinusEstimate AdmissibleShortHGaussianGeometry

/-- Literal broad outer-v H profile, with every original arithmetic factor. -/
def outer {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(x : Space 4) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*
    ((weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x:ℝ):ℂ)*
    AdmissibleShortHProfile.normalization χ true x*
    JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e) x*
    AdmissibleShortSinhOuterPhysical.fourier χ T Δ ((v.1+1:ℕ):ℝ) ((q:ℝ)*x 3) R v.2 (realFrequency e x)

/-- Exact original retained H profile at an actual positive point is finite genuine shells
plus the literal outer-v H profile. Both original signs and the original R survive. -/
theorem pointwise {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    {x : Space 4}(hx : x∈positive)(N : ℕ)(hN : 2*height q v.2 x*SinhDyadicMass.radius N≤R) :
    piece χ T Δ R v e (fun x=>weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x) 1 x=
      outer χ T Δ R M v e k x+
        ∑n∈Finset.range N,(AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k 1 x+
          AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k (-1) x) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q v.2 := div_pos (DyadicPoisson.scales_pos v.2 0) hq
  have hY₂ : 0<secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos (by positivity)) (DyadicPoisson.scales_pos v.2 1))
      (DyadicPoisson.scales_pos v.2 2)) (sq_pos_of_pos hq)
  have he := SinhInwardIntegral.unit_split χ hΔ hDT hY₁ hY₂ (AdmissibleShortHGaussianGeometry.height_pos q v.2 hx) hR
    (AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e x) N hN
  have hf : AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e x=
      (fun i=>HActualMellin.realSigns e i*x i.castSucc*DyadicPoisson.scales v.2 i/((q:ℝ)*x 3)) := rfl
  rw [hf] at he
  unfold piece AdmissibleShortSinhPhysical.fourierPiece AdmissibleShortSinhPhysical.unitPiece
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
  change _*(_*AdmissibleShortSinhPartition.unitRetained χ T Δ (firstScale q v.2)
    (secondScale q ((v.1+1:ℕ):ℝ) v.2) (height q v.2 x) R (AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e x))=_
  rw [hf,he]
  simp only [outer,AdmissibleShortSinhOuterPhysical.fourier,SinhInwardIntegral.unitShell,
    AdmissibleShortSinhHProfile.profile,SinhInwardIntegral.shell,mul_add,Finset.sum_add_distrib,
    ←Finset.mul_sum,realFrequency,AdmissibleShortHGaussianGeometry.frequency,
    height,argumentScale,TriplePhaseStationaryDyadic.heightScale,
    div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

/-- One uniform depth gives an identity of entire original H profiles on every selected
resonance packet, including outside the positive support. -/
theorem profile_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hcenter : AdmissibleShortPhysicalBranches.physicalX q v k≤8*T)(N : ℕ)
    (hN : 32*T*SinhDyadicMass.radius N≤R) :
    piece χ T Δ R v e (fun x=>weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x) 1=
      fun x=>outer χ T Δ R M v e k x+
        ∑n∈Finset.range N,(AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k 1 x+
          AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k (-1) x) := by
  funext x
  by_cases hw : weight k x=0
  · simp only [piece,outer,AdmissibleShortSinhHProfile.profile,hw,zero_mul,Complex.ofReal_zero,mul_zero,
      add_zero,Finset.sum_const_zero]
  · have hxk : x∈Function.support (packet (fun _=>1) k) := by
      simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hw
    have hx : x∈positive := by
      intro i
      exact (div_pos (scales_pos k i) (by norm_num)).trans_le (support_scales _ k hxk i).1
    have hh : height q v.2 x≤16*T := by
      have hh := (AdmissibleShortPhysicalBranches.support_physicalX (q:=q) v hxk).2
      have hn : AdmissibleShortPhysicalBranches.numerator v=TriplePhaseStationaryDyadic.heightScale v.2 := by
        simp only [AdmissibleShortPhysicalBranches.numerator,TriplePhaseStationaryDyadic.heightScale,
          volumeScale,Fin.prod_univ_three]
      rw [hn] at hh
      change height q v.2 x≤2*AdmissibleShortPhysicalBranches.physicalX q v k at hh
      linarith only [hh,hcenter]
    apply pointwise χ hΔ hDT hR M v e k hx N
    exact (show 2*height q v.2 x*SinhDyadicMass.radius N≤32*T*SinhDyadicMass.radius N by
      nlinarith only [hh,SinhDyadicMass.radius_pos N]).trans hN

lemma outer_term_eq_H {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (T Δ d R : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℤ) :
    AdmissibleShortSinhOuterPhysical.term (r:=r) χ T Δ d R n m=
      AdmissibleShortHArithmetic.multiplier χ true/((q:ℂ)*((q*r:ℕ):ℂ)^2)*
        (AdmissibleShortHArithmetic.coefficient χ true m r*AdmissibleShortHArithmetic.phase (q:=q) (r:=r) true m*
          AdmissibleShortSinhOuterPhysical.fourier χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ))) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hc : ((q*r:ℕ):ℂ)≠0 := by exact_mod_cast NeZero.ne (q*r)
  rw [AdmissibleShortHArithmetic.coefficient_phase χ hχ]
  unfold AdmissibleShortSinhOuterPhysical.term
  symm
  calc
    _ = (AdmissibleShortHArithmetic.multiplier χ true*AdmissibleShortHArithmetic.multiplier χ true)*
        ((AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ true m*
          AdmissibleShortSinhOuterPhysical.fourier χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)))/((q*r:ℕ):ℂ)) := by field_simp
    _ = _ := by rw [AdmissibleShortHArithmetic.multiplier_sq,one_mul]

/-- The outer H profile samples exactly the original complete arithmetic outer term. -/
lemma sampled_outer {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (T Δ R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e) (outer χ T Δ R M v e k) z=
      AdmissibleShortHFullFamily.coefficient q v*
        ((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℝ):ℂ)*
        AdmissibleShortSinhOuterPhysical.positive χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
          (octant e (HActualMellin.frequency z)) := by
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  simp only [AdmissibleShortSinhOuterPhysical.positive,outer_term_eq_H χ hχ,
    AdmissibleShortHProfile.coefficient_point,AdmissibleShortHProfile.phase_point,HSeriesMellin.weightedTerm,
    outer,AdmissibleShortHProfile.normalization,HActualMellin.modulus_point,realFrequency_point]
  push_cast
  ring

/-- Actual weighted H samples of every original retained resonance packet split exactly. -/
theorem sampled_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive){T Δ R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hcenter : AdmissibleShortPhysicalBranches.physicalX q v k≤8*T)(N : ℕ)
    (hN : 32*T*SinhDyadicMass.radius N≤R)(z : GlobalHSeries.Index) :
    AdmissibleShortHFullFamily.coefficient q v*
        ((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℝ):ℂ)*
        AdmissibleShortSinhPhysical.positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
          (octant e (HActualMellin.frequency z)) 1=
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e) (outer χ T Δ R M v e k) z+
        ∑n∈Finset.range N,(HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
          (AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k 1) z+
          HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
          (AdmissibleShortSinhHProfile.profile χ T Δ R (SinhDyadicMass.radius n) M v e k (-1)) z) := by
  rw [←sampled_piece χ hχ T Δ R v e
    (fun x=>weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x) 1 z,
    profile_split χ hΔ hDT hR M v e k hcenter N hN]
  simp only [HSeriesMellin.weightedTerm,mul_add,Finset.mul_sum,Finset.sum_add_distrib]

end DirichletWeylBound.AdmissibleShortSinhRetainedAssembly
