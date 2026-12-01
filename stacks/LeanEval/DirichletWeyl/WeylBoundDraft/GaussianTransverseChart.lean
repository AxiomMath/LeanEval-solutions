module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.GaussianTransverseChart
open AdmissibleShortTransverseGeometry
abbrev PhysicalSpace := AdmissibleShortFullLogGaussianPhysical.Space

def scaled (a : Fin 3 → ℝ) (z : Space) : Fin 3 → ℝ :=
  fun i => a i*Real.exp (-z i.castSucc)
def base (a : Fin 3 → ℝ) (z : Space) : PhysicalSpace := coordinates 0 0 0 a (z,0)
def offset (u v r₁ r₂ : ℝ) : PhysicalSpace := WithLp.toLp 2 ![u,v,0,0,0,r₁,r₂]

lemma contDiff_joint : ContDiff ℝ ∞ (fun p : Space×(Fin 3 → ℝ) => base p.2 p.1) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> dsimp [base,coordinates] <;> fun_prop

lemma shifted (u v r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z h : Space) :
    coordinates u r₁ r₂ a (h+z,v)=base (scaled a z) h+offset (u+z 3) v r₁ r₂ := by
  ext i
  fin_cases i <;> simp [coordinates,base,scaled,offset,Real.exp_add] <;> ring

lemma jet_eq (u v r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) {n : ℕ} (hn : n≠0) :
    iteratedFDeriv ℝ n (fun h => coordinates u r₁ r₂ a (h,v)) z=
      iteratedFDeriv ℝ n (base (scaled a z)) 0 := by
  have hb : ContDiff ℝ ∞ (base (scaled a z)) :=
    contDiff_joint.comp (contDiff_id.prodMk contDiff_const)
  have hconst : ContDiff ℝ ∞ (fun _ : Space => offset (u+z 3) v r₁ r₂) := contDiff_const
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) n z (0:Space)
    (f := fun h => coordinates u r₁ r₂ a (h,v))
  simp only [zero_add] at he
  rw [←he]
  simp_rw [shifted]
  rw [fun_iteratedFDeriv_add_apply (hb.contDiffAt.of_le (by simp))
    (hconst.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp

/-- Genuine positive-order normalized logarithmic-coordinate jets are controlled by
only the current stationary point, independently of all free logarithmic scales. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀n,1≤n → n≤N → ∀u v r₁ r₂ a z,scaled a z∈A →
      ‖iteratedFDeriv ℝ n (fun h => coordinates u r₁ r₂ a (h,v)) z‖≤D^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_joint
    ((isCompact_singleton (x := (0:Space))).prod hA) N
  refine ⟨D,hD,?_⟩
  intro n hn hnN u v r₁ r₂ a z ha
  rw [jet_eq u v r₁ r₂ a z (by omega : n≠0)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun p : Space×(Fin 3 → ℝ) => base p.2 p.1) (0,scaled a z)‖ :=
      PartialJetNorm.norm_slice_le contDiff_joint n 0 (scaled a z)
    _ ≤ D := hb n hnN (0,scaled a z) ⟨rfl,ha⟩
    _ ≤ D^n := by simpa only [pow_one] using pow_le_pow_right₀ hD hn

end DirichletWeylBound.GaussianTransverseChart
