module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryFrequencyCutoff

/-- One on [1/4,4], with support strictly between 1/8 and 8. -/
def scalar (x : ℝ) : ℝ := Real.smoothTransition (8*x-1)*Real.smoothTransition (2-x/4)

lemma scalar_nonneg (x : ℝ) : 0≤scalar x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma scalar_le_one (x : ℝ) : scalar x≤1 := by
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (by norm_num)

lemma scalar_one {x : ℝ} (hx : x∈Icc (1/4 : ℝ) 4) : scalar x=1 := by
  rw [scalar,Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]),one_mul]

lemma scalar_support {x : ℝ} (hx : scalar x≠0) : x∈Ioo (1/8 : ℝ) 8 := by
  constructor
  · by_contra h
    exact hx (by rw [scalar,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
  · by_contra h
    exact hx (by rw [scalar,Real.smoothTransition.zero_of_nonpos (x := 2-x/4) (by linarith),mul_zero])

lemma contDiff_scalar : ContDiff ℝ ∞ scalar :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The actual three-frequency smooth partition. -/
def theta (a : Fin 3 → ℝ) : ℝ := ∏ i, scalar (a i)

lemma theta_nonneg (a : Fin 3 → ℝ) : 0≤theta a :=
  Finset.prod_nonneg (fun i _ => scalar_nonneg (a i))

lemma theta_le_one (a : Fin 3 → ℝ) : theta a≤1 :=
by
  calc
    _ ≤ ∏ _i : Fin 3, (1 : ℝ) := Finset.prod_le_prod₀ (fun i _ => scalar_nonneg (a i)) (fun i _ => scalar_le_one (a i))
    _ = 1 := by simp

lemma theta_one {a : Fin 3 → ℝ} (ha : a∈Icc (fun _ => 1/4) (fun _ => 4)) : theta a=1 := by
  apply Finset.prod_eq_one
  intro i _
  exact scalar_one ⟨ha.1 i,ha.2 i⟩

lemma theta_support {a : Fin 3 → ℝ} (ha : theta a≠0) : ∀ i, a i∈Ioo (1/8 : ℝ) 8 := by
  intro i
  exact scalar_support ((Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ i))

lemma support_theta : Function.support theta ⊆ Icc (fun _ => 1/8) (fun _ => 8) := by
  intro a ha
  exact ⟨fun i => (theta_support ha i).1.le,fun i => (theta_support ha i).2.le⟩

lemma contDiff_theta : ContDiff ℝ ∞ theta := by
  apply contDiff_prod
  intro i _
  exact contDiff_scalar.comp (contDiff_apply ℝ (fun _ => ℝ) i)

lemma hasCompactSupport_theta : HasCompactSupport theta :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_theta

/-- Finite genuine derivatives of the fixed partition are uniformly bounded globally. -/
theorem exists_jet_bound (N : ℕ) : ∃ D : ℝ, 0<D ∧
    ∀ j≤N, ∀ a, ‖iteratedFDeriv ℝ j theta a‖≤D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_theta
    (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => (1/8 : ℝ)) (fun _ => 8))) N
  refine ⟨D,by linarith,?_⟩
  exact CompactJetBounds.jet_bound_global isClosed_Icc support_theta (by linarith) N hb

lemma complement_nonneg (a : Fin 3 → ℝ) : 0≤1-theta a := sub_nonneg.mpr (theta_le_one a)
lemma complement_le_one (a : Fin 3 → ℝ) : 1-theta a≤1 := by linarith [theta_nonneg a]

end DirichletWeylBound.StationaryFrequencyCutoff
