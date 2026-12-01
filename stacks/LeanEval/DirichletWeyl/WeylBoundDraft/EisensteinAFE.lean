module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinProductKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeSquare
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeight
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinAFE

open Complex MeasureTheory
open scoped Topology

/-- An indexed Mellin term, with a positive integer frequency. -/
def mellinTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t Q : ℝ)
    (a : ℂ) (N : ℕ+) (v : ℝ) : ℂ :=
  a / (N.val : ℂ) ^ (1 / 2 + AFEWeight.line 2 v) *
    GL2AFEWeight.integrand χ j t (1 / Q) (AFEWeight.line 2 v)

/-- Its actual GL2 weighted coefficient. -/
def weightedTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t Q : ℝ)
    (a : ℂ) (N : ℕ+) : ℂ :=
  a / (Real.sqrt (N.val : ℝ) : ℂ) * GL2AFEWeight.weight χ j t (N.val / Q)

theorem nat_half_cpow (N : ℕ+) :
    (N.val : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (N.val : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  norm_num

theorem mellinTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℝ)
    {Q : ℝ} (hQ : 0 < Q) (a : ℂ) (N : ℕ+) (v : ℝ) :
    mellinTerm χ j t Q a N v = a / (Real.sqrt (N.val : ℝ) : ℂ) *
      GL2AFEWeight.integrand χ j t (N.val / Q) (AFEWeight.line 2 v) := by
  have hn : (N.val : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hp : (N.val : ℂ) ^ (-AFEWeight.line 2 v) *
      (((1 / Q : ℝ) : ℂ) ^ (-AFEWeight.line 2 v)) =
      (((N.val / Q : ℝ) : ℂ) ^ (-AFEWeight.line 2 v)) := by
    rw [← Complex.ofReal_natCast,
      ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hQ.le),
      ← ofReal_mul]
    congr 2
    ring
  rw [mellinTerm,Complex.cpow_add _ _ hn,nat_half_cpow,div_mul_eq_div_mul_one_div,
    one_div, ← Complex.cpow_neg]
  unfold GL2AFEWeight.integrand
  calc
    _ = a / (Real.sqrt (N.val : ℝ) : ℂ) *
      ((N.val : ℂ) ^ (-AFEWeight.line 2 v) *
        (((1 / Q : ℝ) : ℂ) ^ (-AFEWeight.line 2 v))) *
      GL2AFEWeight.pairRatio χ t (AFEWeight.line 2 v) ^ j *
      exp (((2*j : ℕ) : ℂ) * AFEWeight.line 2 v ^ 2) / AFEWeight.line 2 v := by ring
    _ = _ := by rw [hp]; ring

theorem integrable_mellinTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (hj : 1 ≤ j) (t : ℝ) {Q : ℝ} (hQ : 0 < Q) (a : ℂ) (N : ℕ+) :
    Integrable (mellinTerm χ j t Q a N) := by
  change Integrable (fun v => mellinTerm χ j t Q a N v)
  simp_rw [mellinTerm_eq χ j t hQ]
  exact (GL2AFEWeight.integrable_line χ j hj t
    (div_pos (by exact_mod_cast N.pos) hQ) (by norm_num : (0 : ℝ) < 2)).const_mul _

theorem weightedTerm_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (t : ℝ) {Q : ℝ} (hQ : 0 < Q) (a : ℂ) (N : ℕ+) :
    weightedTerm χ j t Q a N = (((2*Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ v : ℝ, mellinTerm χ j t Q a N v := by
  simp_rw [mellinTerm_eq χ j t hQ]
  rw [integral_const_mul,weightedTerm,GL2AFEWeight.weight,VerticalContour.verticalIntegral]
  simp only [AFEWeight.line]
  ring

/-- The imaginary part of the exponent does not change the absolute Dirichlet coefficient. -/
theorem norm_line_coefficient (a : ℂ) (N : ℕ+) (v : ℝ) :
    ‖a / (N.val : ℂ) ^ (1/2 + AFEWeight.line 2 v)‖ =
      ‖a / (N.val : ℂ) ^ (5/2 : ℂ)‖ := by
  simp only [norm_div,Complex.norm_natCast_cpow_of_pos N.pos]
  norm_num [AFEWeight.line]

/-- The absolute integrals are summable, using genuine half-plane coefficient summability. -/
theorem summable_integral_norm {ι : Type*} [Countable ι] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    {Q : ℝ} (hQ : 0 < Q) (a : ι → ℂ) (N : ι → ℕ+)
    (hs : Summable (fun i => a i / ((N i).val : ℂ) ^ (5/2 : ℂ))) :
    Summable (fun i => ∫ v : ℝ, ‖mellinTerm χ j t Q (a i) (N i) v‖) := by
  obtain ⟨A,hA,hbound⟩ := GL2AFEWeight.exists_strip_majorant χ j hj t
    (one_div_pos.mpr hQ) (by norm_num : (0 : ℝ) < 2) (le_refl (2 : ℝ))
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun v => norm_nonneg _))
    (f := fun i => ‖a i / ((N i).val : ℂ) ^ (5/2 : ℂ)‖ * A *
      ∫ v : ℝ, GL2AFEWeight.envelope j 0 v)
  · intro i
    rw [← integral_const_mul]
    apply integral_mono (integrable_mellinTerm χ j hj t hQ (a i) (N i)).norm
      ((GL2AFEWeight.integrable_envelope j 0 hj).const_mul _)
    intro v
    dsimp only
    rw [mellinTerm,norm_mul,norm_line_coefficient]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (hbound 2 ⟨le_rfl,le_rfl⟩ v) (norm_nonneg _)
  · exact (hs.norm.mul_right A).mul_right _

/-- A reusable, fully justified sum-integral interchange for the actual GL2 weights. -/
theorem hasSum_weightedTerm {ι : Type*} [Countable ι] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    {Q : ℝ} (hQ : 0 < Q) (a : ι → ℂ) (N : ι → ℕ+)
    (hs : Summable (fun i => a i / ((N i).val : ℂ) ^ (5/2 : ℂ))) :
    HasSum (fun i => weightedTerm χ j t Q (a i) (N i))
      ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, ∑' i, mellinTerm χ j t Q (a i) (N i) v) := by
  have h := (hasSum_integral_of_summable_integral_norm
    (fun i => integrable_mellinTerm χ j hj t hQ (a i) (N i))
    (summable_integral_norm χ j hj t hQ a N hs)).mul_left (((2*Real.pi)⁻¹ : ℝ) : ℂ)
  simpa only [← weightedTerm_eq_integral χ j t hQ] using h

/-- The genuine coefficient series restricted to positive integers. -/
theorem tsum_positive_coefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, EisensteinHecke.coefficient q χ t n.val / (n.val : ℂ)^s) =
      EisensteinProductKernel.LProduct χ t s := by
  rw [← EisensteinHecke.tsum_coefficient q χ t hs]
  apply tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n})
    (f := fun n => EisensteinHecke.coefficient q χ t n / (n : ℂ)^s)
  intro n hn
  by_contra h
  have : n = 0 := by simpa only [Set.mem_ofPred_eq,not_lt,Nat.le_zero] using h
  subst n
  simp at hn

theorem summable_positive_coefficient {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ+ => EisensteinHecke.coefficient q χ t n.val / (n.val : ℂ)^s) :=
  (EisensteinHecke.summable_coefficient_quotient q χ t hs).subtype _

/-- The actual square series has its actual analytic value. -/
theorem tsum_square_coefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 2 < s.re) :
    (∑' p : HeckeSquare.TripleIndex q,
      HeckeSquare.tripleTerm q (EisensteinHecke.coefficient q χ t) s p) =
      EisensteinProductKernel.LProduct χ t s ^ 2 := by
  rw [← HeckeSquare.series_identity (EisensteinHecke.hecke_relation q χ t)
    (by norm_num : (0 : ℝ) ≤ 1) (EisensteinHecke.coefficient_growth q χ t) (by linarith)]
  have h := summable_positive_coefficient χ t (show 1 < s.re by linarith)
  rw [pow_two,← tsum_positive_coefficient χ t (show 1 < s.re by linarith),
    tsum_mul_tsum_of_summable_norm h.norm h.norm]
  apply tsum_congr
  intro p
  rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  ring

/-- Product-kernel factorization, including the equal parity of inverse characters. -/
theorem kernel_pair_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (z : ℂ) (hz : 0 < (1/2 + z).re) :
    CompletedKernel.kernel χ t z * CompletedKernel.kernel χ⁻¹ (-t) z =
      (q : ℂ)^z * GL2AFEWeight.pairRatio χ t z *
      EisensteinProductKernel.LProduct χ t (1/2+z) * exp (2*z^2) := by
  have hp : 0 < (CompletedKernel.centralPoint t + z).re := by
    simpa [CompletedKernel.centralPoint] using hz
  have hm : 0 < (CompletedKernel.centralPoint (-t) + z).re := by
    simpa [CompletedKernel.centralPoint] using hz
  rw [CompletedKernel.kernel_right_expression χ t z hp,
    CompletedKernel.kernel_right_expression χ⁻¹ (-t) z hm]
  simp only [gammaFactor_inv]
  have hq : (q : ℂ)^(z/2) * (q : ℂ)^(z/2) = (q : ℂ)^z := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast NeZero.ne q)]
    congr 1
    ring
  have he : exp (z^2) * exp (z^2) = exp (2*z^2) := by
    rw [← exp_add]
    congr 1
    ring
  have hplus : CompletedKernel.centralPoint t + z = (1/2+z)+I*t := by
    unfold CompletedKernel.centralPoint
    ring
  have hminus : CompletedKernel.centralPoint (-t) + z = (1/2+z)-I*t := by
    simp only [CompletedKernel.centralPoint,ofReal_neg]
    ring
  unfold GL2AFEWeight.pairRatio EisensteinProductKernel.LProduct AFEWeight.criticalPoint
  change _ = (q : ℂ)^z *
    (χ.gammaFactor (CompletedKernel.centralPoint t+z) / χ.gammaFactor (CompletedKernel.centralPoint t) *
      (χ.gammaFactor (CompletedKernel.centralPoint (-t)+z) / χ.gammaFactor (CompletedKernel.centralPoint (-t)))) *
    (χ.LFunction _ * χ⁻¹.LFunction _) * exp (2*z^2)
  rw [← hplus,← hminus,← hq,← he]
  ring

theorem conductor_power {q : ℕ} (j : ℕ) (z : ℂ) :
    (((1 / (q : ℝ)^j : ℝ) : ℂ))^(-z) = ((q : ℂ)^z)^j := by
  rw [ofReal_div,Complex.div_cpow_ofReal_nonneg (by norm_num) (by positivity),
    ofReal_one,one_cpow,Complex.cpow_neg,one_div,inv_inv,ofReal_pow,ofReal_natCast,
    ← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

theorem kernel_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (j : ℕ) (t : ℝ) (z : ℂ) (hz : 0 < (1/2+z).re) :
    EisensteinProductKernel.kernel χ j t z / z =
      EisensteinProductKernel.LProduct χ t (1/2+z)^j *
        GL2AFEWeight.integrand χ j t (1/(q : ℝ)^j) z := by
  rw [EisensteinProductKernel.kernel,kernel_pair_right χ t z hz,
    GL2AFEWeight.integrand,conductor_power]
  simp only [mul_pow]
  have he : exp (2*z^2)^j = exp (((2*j : ℕ) : ℂ)*z^2) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  ring

/-- The contour identity and legitimate interchange give a true sum, not a formal expansion. -/
theorem hasSum_norm_piece {ι : Type*} [Countable ι] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (a : ι → ℂ) (N : ι → ℕ+)
    (hs : Summable (fun i => a i / ((N i).val : ℂ)^(5/2 : ℂ)))
    (hseries : ∀ v : ℝ, (∑' i, a i / ((N i).val : ℂ)^(1/2+AFEWeight.line 2 v)) =
      EisensteinProductKernel.LProduct χ t (1/2+AFEWeight.line 2 v)^j) :
    HasSum (fun i => weightedTerm χ j t ((q : ℝ)^j) (a i) (N i))
      (((‖χ.LFunction (CompletedKernel.centralPoint t)‖^(2*j) : ℝ) : ℂ) / 2) := by
  have hQ : 0 < (q : ℝ)^j := pow_pos (by exact_mod_cast NeZero.pos q) _
  have h := hasSum_weightedTerm χ j hj t hQ a N hs
  simp only [mellinTerm,tsum_mul_right,hseries] at h
  have hk (v : ℝ) := kernel_right χ j t (AFEWeight.line 2 v) (by norm_num [AFEWeight.line])
  simp_rw [← hk] at h
  convert h using 1
  have hc := EisensteinProductKernel.norm_power_eq_line_integral χ hχ hne j hj t 2 (by norm_num)
  change _ = (∫ v : ℝ, EisensteinProductKernel.kernel χ j t (AFEWeight.line 2 v) /
    AFEWeight.line 2 v) / (Real.pi : ℂ) at hc
  rw [hc]
  push_cast
  ring

/-- The one-piece summand uses the actual Eisenstein coefficients and actual weight. -/
def oneTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ+) : ℂ :=
  weightedTerm χ 1 t q (EisensteinHecke.coefficient q χ t n.val) n

/-- The positive frequency carried by the exact square Hecke expansion. -/
def squareFrequency {q : ℕ} (p : HeckeSquare.TripleIndex q) : ℕ+ :=
  ⟨p.1.val.val^2*p.2.1.val*p.2.2.val,
    mul_pos (mul_pos (pow_pos p.1.val.pos _) p.2.1.pos) p.2.2.pos⟩

/-- The three-index square AFE summand. -/
def squareTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (p : HeckeSquare.TripleIndex q) : ℂ :=
  weightedTerm χ 2 t ((q : ℝ)^2)
    (EisensteinHecke.coefficient q χ t (p.2.1.val*p.2.2.val)) (squareFrequency p)

theorem summable_oneTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (oneTerm χ t) :=
  (hasSum_weightedTerm χ 1 (by norm_num) t (by exact_mod_cast NeZero.pos q)
    (fun n : ℕ+ => EisensteinHecke.coefficient q χ t n.val) id
    (summable_positive_coefficient χ t (by norm_num))).summable

theorem summable_squareTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (squareTerm χ t) :=
  (hasSum_weightedTerm χ 2 (by norm_num) t (sq_pos_of_pos (by exact_mod_cast NeZero.pos q))
    (fun p : HeckeSquare.TripleIndex q => EisensteinHecke.coefficient q χ t (p.2.1.val*p.2.2.val))
    squareFrequency (EisensteinHecke.summable_square_triple q χ t (by norm_num))).summable

theorem hasSum_oneTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    HasSum (oneTerm χ t) (((‖χ.LFunction (CompletedKernel.centralPoint t)‖^2 : ℝ) : ℂ)/2) := by
  have h := hasSum_norm_piece χ hχ hne 1 (by norm_num) t
    (fun n : ℕ+ => EisensteinHecke.coefficient q χ t n.val) id
    (summable_positive_coefficient χ t (by norm_num))
    (fun v => by simpa using (tsum_positive_coefficient χ t
      (s := 1/2+AFEWeight.line 2 v) (by norm_num [AFEWeight.line])))
  unfold oneTerm
  simpa only [pow_one,Nat.mul_one,id_eq] using h

theorem hasSum_squareTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    HasSum (squareTerm χ t) (((‖χ.LFunction (CompletedKernel.centralPoint t)‖^4 : ℝ) : ℂ)/2) := by
  exact hasSum_norm_piece χ hχ hne 2 (by norm_num) t
    (fun p : HeckeSquare.TripleIndex q => EisensteinHecke.coefficient q χ t (p.2.1.val*p.2.2.val))
    squareFrequency (EisensteinHecke.summable_square_triple q χ t (by norm_num))
    (fun v => tsum_square_coefficient χ t (by norm_num [AFEWeight.line]))

theorem sqrt_squareFrequency {q : ℕ} (p : HeckeSquare.TripleIndex q) :
    Real.sqrt ((squareFrequency p).val : ℝ) =
      p.1.val.val * Real.sqrt ((p.2.1.val*p.2.2.val : ℕ) : ℝ) := by
  change Real.sqrt (((p.1.val.val^2*p.2.1.val*p.2.2.val : ℕ) : ℝ)) = _
  push_cast
  rw [mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

theorem squareTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (p : HeckeSquare.TripleIndex q) :
    squareTerm χ t p = EisensteinHecke.coefficient q χ t (p.2.1.val*p.2.2.val) /
      ((p.1.val.val : ℂ) * (Real.sqrt ((p.2.1.val*p.2.2.val : ℕ) : ℝ) : ℂ)) *
      GL2AFEWeight.weight χ 2 t (((p.1.val.val^2*p.2.1.val*p.2.2.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  rw [squareTerm,weightedTerm,sqrt_squareFrequency,ofReal_mul,ofReal_natCast]
  rfl

/-- The actual one-piece approximate functional equation for the selected Eisenstein value. -/
theorem norm_sq_eq_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^2 : ℝ) : ℂ) =
      2 * ∑' n : ℕ+, EisensteinHecke.coefficient q χ t n.val / (Real.sqrt (n.val : ℝ) : ℂ) *
        GL2AFEWeight.weight χ 1 t (n.val / q) := by
  have h := (hasSum_oneTerm χ hχ hne t).tsum_eq
  change (∑' n : ℕ+, EisensteinHecke.coefficient q χ t n.val / (Real.sqrt (n.val : ℝ) : ℂ) *
    GL2AFEWeight.weight χ 1 t (n.val / q)) = _ at h
  rw [h]
  ring

/-- The exact d,m,n AFE, with actual joint absolute summability established above. -/
theorem norm_four_eq_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^4 : ℝ) : ℂ) =
      2 * ∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' m : ℕ+, ∑' n : ℕ+,
        EisensteinHecke.coefficient q χ t (m.val*n.val) /
          ((d.val.val : ℂ) * (Real.sqrt ((m.val*n.val : ℕ) : ℝ) : ℂ)) *
        GL2AFEWeight.weight χ 2 t (((d.val.val^2*m.val*n.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  have hs := summable_squareTerm χ t
  have h := (hasSum_squareTerm χ hχ hne t).tsum_eq
  rw [hs.tsum_prod] at h
  simp_rw [(hs.prod_factor _).tsum_prod,squareTerm_eq] at h
  rw [h]
  ring

/-- The paper's d,n1,n2,n3 order, with coprime d and strictly positive frequencies. -/
abbrev CubicIndex (q : ℕ) := {d : ℕ+ // d.val.Coprime q} × ℕ+ × ℕ+ × ℕ+

/-- The exact permutation connecting the two absolutely convergent series to the cubic index. -/
def cubicEquiv (q : ℕ) : CubicIndex q ≃ ℕ+ × HeckeSquare.TripleIndex q where
  toFun p := (p.2.1,p.1,p.2.2.1,p.2.2.2)
  invFun p := (p.2.1,p.1,p.2.2.1,p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def cubicTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : CubicIndex q) : ℂ :=
  oneTerm χ t p.2.1 * squareTerm χ t (p.1,p.2.2.1,p.2.2.2)

/-- Absolute summability of the full four-index cubic expression, before rearranging it. -/
theorem summable_cubicTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (cubicTerm χ t) :=
  (cubicEquiv q).summable_iff.mpr
    (summable_mul_of_summable_norm (summable_oneTerm χ t).norm (summable_squareTerm χ t).norm)

theorem cubicTerm_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : CubicIndex q) :
    cubicTerm χ t p =
      EisensteinHecke.coefficient q χ t p.2.1.val *
      EisensteinHecke.coefficient q χ t (p.2.2.1.val*p.2.2.2.val) /
        ((p.1.val.val : ℂ) *
          (Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ) : ℂ)) *
      GL2AFEWeight.weight χ 1 t (p.2.1.val/q) *
      GL2AFEWeight.weight χ 2 t
        (((p.1.val.val^2*p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  rw [cubicTerm,oneTerm,weightedTerm,squareTerm_eq]
  have hs : Real.sqrt ((p.2.1.val*p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ) =
      Real.sqrt (p.2.1.val : ℝ) * Real.sqrt ((p.2.2.1.val*p.2.2.2.val : ℕ) : ℝ) := by
    rw [Nat.mul_assoc,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  rw [hs,ofReal_mul]
  dsimp only
  ring

/-- Multiplication is justified by joint absolute convergence and its exact index bijection. -/
theorem tsum_cubicTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    (∑' p : CubicIndex q, cubicTerm χ t p) =
      (((‖χ.LFunction (CompletedKernel.centralPoint t)‖^6 : ℝ) : ℂ)/4) := by
  have he := (cubicEquiv q).tsum_eq (fun p : ℕ+ × HeckeSquare.TripleIndex q =>
    oneTerm χ t p.1 * squareTerm χ t p.2)
  change (∑' p : CubicIndex q, cubicTerm χ t p) = _ at he
  rw [he,← tsum_mul_tsum_of_summable_norm (summable_oneTerm χ t).norm
    (summable_squareTerm χ t).norm,(hasSum_oneTerm χ hχ hne t).tsum_eq,
    (hasSum_squareTerm χ hχ hne t).tsum_eq]
  push_cast
  ring

/-- The genuine selected-Eisenstein cubic AFE; it does not assert any full spectral moment. -/
theorem norm_six_eq_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^6 : ℝ) : ℂ) =
      4 * ∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' n1 : ℕ+, ∑' n2 : ℕ+, ∑' n3 : ℕ+,
        EisensteinHecke.coefficient q χ t n1.val *
        EisensteinHecke.coefficient q χ t (n2.val*n3.val) /
          ((d.val.val : ℂ) * (Real.sqrt ((n1.val*n2.val*n3.val : ℕ) : ℝ) : ℂ)) *
        GL2AFEWeight.weight χ 1 t (n1.val/q) *
        GL2AFEWeight.weight χ 2 t (((d.val.val^2*n2.val*n3.val : ℕ) : ℝ)/(q : ℝ)^2) := by
  have hs := summable_cubicTerm χ t
  have h := tsum_cubicTerm χ hχ hne t
  rw [hs.tsum_prod] at h
  simp_rw [(hs.prod_factor _).tsum_prod,((hs.prod_factor _).prod_factor _).tsum_prod,cubicTerm_eq] at h
  rw [h]
  ring

/-- Explicit absolute convergence for the one-piece AFE. -/
theorem summable_norm_oneTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (fun n : ℕ+ => ‖oneTerm χ t n‖) := (summable_oneTerm χ t).norm

/-- Explicit joint absolute convergence in all three square indices. -/
theorem summable_norm_squareTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (fun p : HeckeSquare.TripleIndex q => ‖squareTerm χ t p‖) :=
  (summable_squareTerm χ t).norm

/-- Explicit joint absolute convergence in all four cubic indices. -/
theorem summable_norm_cubicTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (fun p : CubicIndex q => ‖cubicTerm χ t p‖) := (summable_cubicTerm χ t).norm

end DirichletWeylBound.EisensteinAFE
