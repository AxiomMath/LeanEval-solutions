module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNegativeJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetZRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddZRegularity
open UpperHalfPlane Complex Set TernaryThetaCoordinates TernaryThetaPartialDerivatives
open TernaryThetaCosetKernel TernaryThetaDiscriminant TernaryThetaCosetZRegularity
open TernaryThetaNegativeJets
open scoped ContDiff

lemma weighted_scalar_bounds (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (n : ℕ)
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) :
    ∃ b : (Fin 3→ℤ)→ℝ, Summable b ∧ ∀w p,p∈K →
      (1+‖point N r w‖)*‖iteratedFDeriv ℝ n (fun z => scalarTerm (logPoint z) τ.re τ.im (point N r w)) p‖≤b w := by
  obtain ⟨a,C,ha,hC,h⟩ := TernaryThetaZGaussian.compact_bound hK τ.im_pos le_rfl n
  refine ⟨(fun w => C*((1+‖point N r w‖)^(2*n+1)*Real.exp (-a*‖point N r w‖^2))),
    (summable_point_polynomial N r ha (2*n+1)).mul_left C,?_⟩
  intro w p hp
  have hb := (norm_iterated_scalarTerm n p τ.re τ.im (point N r w)).trans
    (h p hp τ.im ⟨le_rfl,le_rfl⟩ (point N r w))
  calc
    _ ≤ (1+‖point N r w‖)*(C*(1+‖point N r w‖)^(2*n)*Real.exp (-a*‖point N r w‖^2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [pow_succ];ring_nf

lemma product_smooth (u v : ℝ) (w : Fin 3→ℝ) :
    ContDiff ℝ ∞ (fun p => logNegative p w*scalarTerm (logPoint p) u v w) :=
  (logNegative_contDiff w).mul (contDiff_scalarTerm u v w)

lemma product_bounds (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds (fun w => iteratedFDeriv ℝ n
      (fun p => logNegative p (point N r w)*scalarTerm (logPoint p) τ.re τ.im (point N r w))) := by
  intro K hK
  obtain ⟨B,hB,hN⟩ := compact_jet_bound hK n
  choose b hb h using fun j => weighted_scalar_bounds N r τ j hK
  refine ⟨(fun w => ∑i∈Finset.range (n+1),(n.choose i:ℝ)*B*b (n-i) w),?_,?_⟩
  · exact summable_sum (fun i _ => (hb (n-i)).mul_left _)
  intro w p hp
  apply (norm_iteratedFDeriv_mul_le (logNegative_contDiff (point N r w))
    (contDiff_scalarTerm τ.re τ.im (point N r w)) p (by simp)).trans
  apply Finset.sum_le_sum
  intro i hi
  have hneg := (hN p hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (point N r w)).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (point N r w)] : ‖point N r w‖≤1+‖point N r w‖) hB.le)
  calc
    _ ≤ (n.choose i:ℝ)*(B*(1+‖point N r w‖))*
        ‖iteratedFDeriv ℝ (n-i) (fun z => scalarTerm (logPoint z) τ.re τ.im (point N r w)) p‖ := by gcongr
    _ = (n.choose i:ℝ)*B*((1+‖point N r w‖)*
        ‖iteratedFDeriv ℝ (n-i) (fun z => scalarTerm (logPoint z) τ.re τ.im (point N r w)) p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h (n-i) w p hp) (by positivity)

variable {q : ℕ} [NeZero q]

/-- Literal fixed-character, normalized odd lattice summand in the source logarithmic chart. -/
def logTerm (χ : DirichletCharacter ℂ q) (τ : ℍ) (w : Fin 3→ℤ) (p : ℝ×ℝ) : ℂ :=
  ((τ.im^(3/2:ℝ):ℝ):ℂ)*χ (w 0:ZMod q)*
    (logNegative p (point (q*q) 0 w)*scalarTerm (logPoint p) τ.re τ.im (point (q*q) 0 w))

omit [NeZero q] in
lemma logTerm_smooth (χ : DirichletCharacter ℂ q) (τ : ℍ) (w : Fin 3→ℤ) :
    ContDiff ℝ ∞ (logTerm χ τ w) :=
  contDiff_const.mul (product_smooth τ.re τ.im (point (q*q) 0 w))

lemma logTerm_bounds (χ : DirichletCharacter ℂ q) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds (fun w => iteratedFDeriv ℝ n (logTerm χ τ w)) := by
  intro K hK
  obtain ⟨b,hb,h⟩ := product_bounds (q*q) 0 τ n K hK
  refine ⟨(fun w => ‖((τ.im^(3/2:ℝ):ℝ):ℂ)‖*b w),hb.mul_left _,?_⟩
  intro w p hp
  change ‖iteratedFDeriv ℝ n (fun p =>
    (((τ.im^(3/2:ℝ):ℝ):ℂ)*χ (w 0:ZMod q)) •
      (logNegative p (point (q*q) 0 w)*scalarTerm (logPoint p) τ.re τ.im (point (q*q) 0 w))) p‖≤_
  rw [iteratedFDeriv_const_smul_apply' (a:=(((τ.im^(3/2:ℝ):ℝ):ℂ)*χ (w 0:ZMod q)))
    ((product_smooth τ.re τ.im (point (q*q) 0 w)).contDiffAt.of_le (by simp)),norm_smul,norm_mul]
  have hc : ‖((τ.im^(3/2:ℝ):ℝ):ℂ)‖*‖χ (w 0:ZMod q)‖≤‖((τ.im^(3/2:ℝ):ℝ):ℂ)‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  exact mul_le_mul hc (h w p hp) (norm_nonneg _) (norm_nonneg _)

lemma logTerm_eq_indexed (χ : DirichletCharacter ℂ q) (τ : ℍ) (w : Fin 3→ℤ) (p : ℝ×ℝ) :
    logTerm χ τ w p=((τ.im^(3/2:ℝ):ℝ):ℂ)*TernaryThetaRamifiedOddBounds.indexedTerm χ (logPoint p) τ w := by
  rw [TernaryThetaRamifiedOddRegularity.indexed_formula]
  unfold logTerm TernaryThetaNegativeJets.logNegative TernaryThetaCosetKernel.term
  ring

lemma normalized_eq_tsum (χ : DirichletCharacter ℂ q) (τ : ℍ) (p : ℝ×ℝ) :
    TernaryThetaRamifiedOddFinite.normalized χ (logPoint p) τ=∑'w,logTerm χ τ w p := by
  simp_rw [logTerm_eq_indexed]
  rw [tsum_mul_left,TernaryThetaRamifiedOddFinite.normalized,TernaryThetaRamifiedOddBounds.raw_eq]

lemma contDiff_normalized (χ : DirichletCharacter ℂ q) (τ : ℍ) :
    ContDiff ℝ ∞ (fun p => TernaryThetaRamifiedOddFinite.normalized χ (logPoint p) τ) := by
  simp_rw [normalized_eq_tsum]
  exact CompactSmoothSeries.contDiff_tsum (logTerm_smooth χ τ) (logTerm_bounds χ τ)

lemma iteratedFDeriv_normalized (χ : DirichletCharacter ℂ q) (τ : ℍ) (n : ℕ) (p : ℝ×ℝ) :
    iteratedFDeriv ℝ n (fun p => TernaryThetaRamifiedOddFinite.normalized χ (logPoint p) τ) p=
      ∑'w,iteratedFDeriv ℝ n (logTerm χ τ w) p := by
  simp_rw [normalized_eq_tsum]
  exact congrFun (CompactSmoothSeries.iteratedFDeriv_tsum (logTerm_smooth χ τ) (logTerm_bounds χ τ) n) p

end DirichletWeylBound.TernaryThetaOddZRegularity
