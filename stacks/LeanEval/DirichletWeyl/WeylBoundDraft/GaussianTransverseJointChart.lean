module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransverseChart

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.GaussianTransverseJointChart
open AdmissibleShortTransverseGeometry GaussianTransverseChart
abbrev Joint := Space × ℝ

def base (a : Fin 3 → ℝ) (p : Joint) : PhysicalSpace := coordinates 0 0 0 a p

lemma contDiff_joint : ContDiff ℝ ∞ (fun p : Joint×(Fin 3 → ℝ) => base p.2 p.1) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> dsimp [base,coordinates] <;> fun_prop

lemma shifted (u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (p h : Joint) :
    coordinates u r₁ r₂ a (h+p)=base (scaled a p.1) h+offset (u+p.1 3) p.2 r₁ r₂ := by
  ext i
  fin_cases i <;> simp [coordinates,base,scaled,offset,Real.exp_add] <;> ring

lemma jet_eq (u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (p : Joint) {n : ℕ} (hn : n≠0) :
    iteratedFDeriv ℝ n (coordinates u r₁ r₂ a) p=
      iteratedFDeriv ℝ n (base (scaled a p.1)) 0 := by
  have hb : ContDiff ℝ ∞ (base (scaled a p.1)) :=
    contDiff_joint.comp (contDiff_id.prodMk contDiff_const)
  have hconst : ContDiff ℝ ∞ (fun _ : Joint => offset (u+p.1 3) p.2 r₁ r₂) := contDiff_const
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) n p (0:Joint)
    (f := coordinates u r₁ r₂ a)
  simp only [zero_add] at he
  rw [←he]
  simp_rw [shifted]
  rw [fun_iteratedFDeriv_add_apply (hb.contDiffAt.of_le (by simp))
    (hconst.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp

/-- Positive-order joint (z,v) chart jets are uniform in the free logarithmic scales and v;
only the current normalized stationary point must lie in the given compact. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀n,1≤n → n≤N → ∀u r₁ r₂ a p,scaled a p.1∈A →
      ‖iteratedFDeriv ℝ n (coordinates u r₁ r₂ a) p‖≤D^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_joint
    ((isCompact_singleton (x := (0:Joint))).prod hA) N
  refine ⟨D,hD,?_⟩
  intro n hn hnN u r₁ r₂ a p ha
  rw [jet_eq u r₁ r₂ a p (by omega : n≠0)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun q : Joint×(Fin 3 → ℝ) => base q.2 q.1) (0,scaled a p.1)‖ :=
      PartialJetNorm.norm_slice_le contDiff_joint n 0 (scaled a p.1)
    _ ≤ D := hb n hnN (0,scaled a p.1) ⟨rfl,ha⟩
    _ ≤ D^n := by simpa only [pow_one] using pow_le_pow_right₀ hD hn

end DirichletWeylBound.GaussianTransverseJointChart
