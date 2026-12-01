module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactWeightedSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinAFE
public import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EisensteinCompactMajorant
open Complex EisensteinAFE

/-- Actual GL2 large-argument decay supplies a uniform compact-height weighted-term bound. -/
theorem exists_weighted_bound (j : ℕ) (hj : 1≤j) (T : ℝ) (hT : 0≤T) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t Q : ℝ) (a : ℂ) (N : ℕ+),
      |t|≤T → 0<Q → ‖a‖≤N.val →
      ‖weightedTerm χ j t Q a N‖≤C*Q^4*(N.val:ℝ)^(-3:ℝ) := by
  obtain ⟨C,hC,h⟩ := GL2AFEWeight.exists_weight_decay j hj 2 (by norm_num)
  refine ⟨C*(1+T)^(2*j*2),by positivity,?_⟩
  intro q χ t Q a N ht hQ ha
  apply CompactWeightedSeries.weighted_bound a _ (by exact_mod_cast N.pos) hQ (by positivity) ha
  have hh := h q χ t (N.val/Q) (div_pos (by exact_mod_cast N.pos) hQ)
  norm_num only [Nat.cast_ofNat] at hh
  exact hh.trans (by gcongr)

/-- Uniform majorization of the actual one-piece series by a positive p-series. -/
theorem exists_one_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0≤T) :
    ∃M : ℕ+ → ℝ, Summable M ∧ (∀n,0≤M n) ∧
      ∀t : ℝ,|t|≤T → ∀n,‖oneTerm χ t n‖≤M n := by
  obtain ⟨C,hC,h⟩ := exists_weighted_bound 1 (by norm_num) T hT
  refine ⟨fun n => C*(q:ℝ)^4*(n.val:ℝ)^(-3:ℝ),
    (HeckeSquare.summable_positive_rpow (by norm_num : (-3:ℝ)< -1)).mul_left _,
    fun n => by positivity,?_⟩
  intro t ht n
  exact h χ t q _ n ht (by exact_mod_cast NeZero.pos q) (EisensteinHecke.norm_coefficient_le q χ t n.val)

lemma summable_square_frequency (q : ℕ) :
    Summable (fun p : HeckeSquare.TripleIndex q => ((squareFrequency p).val:ℝ)^(-3:ℝ)) := by
  have h := (HeckeSquare.summable_tripleTerm (q:=q) (A:=fun _ => (1:ℂ))
    (C:=1) (k:=0) (by norm_num) (by intro n hn; simp) (s:=3) (by norm_num)).norm
  apply h.congr
  intro p
  rw [HeckeSquare.tripleTerm,norm_div,norm_one]
  change 1/‖((squareFrequency p).val:ℂ)^(3:ℂ)‖=_
  rw [Complex.norm_natCast_cpow_of_pos (squareFrequency p).pos]
  rw [show (3:ℂ).re=(3:ℝ) from by norm_num,one_div,Real.rpow_neg (by positivity)]

/-- Uniform majorization retains every good divisor and both positive square-series indices. -/
theorem exists_square_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0≤T) :
    ∃M : HeckeSquare.TripleIndex q → ℝ, Summable M ∧ (∀p,0≤M p) ∧
      ∀t : ℝ,|t|≤T → ∀p,‖squareTerm χ t p‖≤M p := by
  obtain ⟨C,hC,h⟩ := exists_weighted_bound 2 (by norm_num) T hT
  refine ⟨fun p => C*((q:ℝ)^2)^4*((squareFrequency p).val:ℝ)^(-3:ℝ),
    (summable_square_frequency q).mul_left _,fun p => by positivity,?_⟩
  intro t ht p
  apply h χ t ((q:ℝ)^2) _ (squareFrequency p) ht (sq_pos_of_pos (by exact_mod_cast NeZero.pos q))
  exact (EisensteinHecke.norm_coefficient_le q χ t _).trans (by
    exact_mod_cast (show p.2.1.val*p.2.2.val≤p.1.val.val^2*p.2.1.val*p.2.2.val by
      have hd : 1≤p.1.val.val^2 := one_le_pow₀ p.1.val.pos
      simpa only [one_mul] using Nat.mul_le_mul_right p.2.2.val (Nat.mul_le_mul_right p.2.1.val hd)))

/-- A true summable majorant uniform on compact spectral intervals for the full four-index term. -/
theorem exists_cubic_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0≤T) :
    ∃M : CubicIndex q → ℝ, Summable M ∧ (∀p,0≤M p) ∧
      ∀t : ℝ,|t|≤T → ∀p,‖cubicTerm χ t p‖≤M p := by
  obtain ⟨M1,hs1,hn1,h1⟩ := exists_one_majorant χ T hT
  obtain ⟨M2,hs2,hn2,h2⟩ := exists_square_majorant χ T hT
  refine ⟨fun p => M1 p.2.1*M2 (p.1,p.2.2.1,p.2.2.2),
    (cubicEquiv q).summable_iff.mpr (hs1.mul_of_nonneg hs2 hn1 hn2),
    fun p => mul_nonneg (hn1 _) (hn2 _),?_⟩
  intro t ht p
  rw [cubicTerm,norm_mul]
  exact mul_le_mul (h1 t ht _) (h2 t ht _) (norm_nonneg _) (hn1 _)

/-- Uniform convergence of the complete cubic series on every compact spectral interval. -/
theorem uniform_cubic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0≤T) :
    TendstoUniformlyOn (fun s : Finset (CubicIndex q) => fun t => ∑p∈s,cubicTerm χ t p)
      (fun t => ∑'p : CubicIndex q,cubicTerm χ t p) Filter.atTop {t : ℝ | |t|≤T} := by
  obtain ⟨M,hM,_,hb⟩ := exists_cubic_majorant χ T hT
  exact tendstoUniformlyOn_tsum hM (fun p t ht => hb t ht p)

/-- Uniform absolute convergence, rather than pointwise summability alone. -/
theorem uniform_norm_cubic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0≤T) :
    TendstoUniformlyOn (fun s : Finset (CubicIndex q) => fun t => ∑p∈s,‖cubicTerm χ t p‖)
      (fun t => ∑'p : CubicIndex q,‖cubicTerm χ t p‖) Filter.atTop {t : ℝ | |t|≤T} := by
  obtain ⟨M,hM,_,hb⟩ := exists_cubic_majorant χ T hT
  exact tendstoUniformlyOn_tsum hM (fun p t ht => by simpa only [norm_norm] using hb t ht p)

end DirichletWeylBound.EisensteinCompactMajorant
