module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransverseChart
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGlobalCompactification

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.GaussianTransverseIndependentChart
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortFullLogGaussianParameters
abbrev Target := ℝ × AdmissibleShortFullLogGaussianAmplitude.Param

/-- The independent spectral coordinate is constant under actual logarithmic transverse changes. -/
def chart (u w r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) : Target :=
  (u+z 3,parameters 0 (scaled a z) w r₁ r₂)

def base (a : Fin 3 → ℝ) (z : Space) : Target := chart 0 0 0 0 a z

def offset (u w r₁ r₂ : ℝ) : Target := (u,parameters 0 0 w r₁ r₂)

lemma contDiff_joint : ContDiff ℝ ∞ (fun p : Space×(Fin 3 → ℝ) => base p.2 p.1) := by
  apply ContDiff.prodMk
  · change ContDiff ℝ ∞ (fun p : Space×(Fin 3 → ℝ) => (0:ℝ)+p.1 3)
    fun_prop
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp [base,chart,parameters,scaled] <;> fun_prop

lemma contDiff_chart (u w r₁ r₂ : ℝ) (a : Fin 3 → ℝ) : ContDiff ℝ ∞ (chart u w r₁ r₂ a) := by
  apply ContDiff.prodMk
  · exact contDiff_const.add (ProductMellin.contDiff_coordinate (3:Fin 4))
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp [chart,parameters,scaled] <;> fun_prop

lemma shifted (u w r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z h : Space) :
    chart u w r₁ r₂ a (h+z)=base (scaled a z) h+offset (u+z 3) w r₁ r₂ := by
  apply Prod.ext
  · simp [chart,base,offset];ring
  · ext i
    fin_cases i <;> simp [chart,base,offset,parameters,scaled,Real.exp_add] <;> ring

lemma jet_eq (u w r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) {n : ℕ} (hn : n≠0) :
    iteratedFDeriv ℝ n (chart u w r₁ r₂ a) z=iteratedFDeriv ℝ n (base (scaled a z)) 0 := by
  have hb : ContDiff ℝ ∞ (base (scaled a z)) := contDiff_joint.comp (contDiff_id.prodMk contDiff_const)
  have hc : ContDiff ℝ ∞ (fun _ : Space => offset (u+z 3) w r₁ r₂) := contDiff_const
  have he := iteratedFDeriv_comp_add_right (𝕜:=ℝ) n z (0:Space) (f:=chart u w r₁ r₂ a)
  simp only [zero_add] at he
  rw [←he]
  simp_rw [shifted]
  rw [fun_iteratedFDeriv_add_apply (hb.contDiffAt.of_le (by simp))
    (hc.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne hn]
  simp

/-- All positive chart jets are bounded independently of u,w,r1,r2. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N : ℕ) :
    ∃D : ℝ,1≤D ∧ ∀n,1≤n → n≤N → ∀u w r₁ r₂ a z,scaled a z∈A →
      ‖iteratedFDeriv ℝ n (chart u w r₁ r₂ a) z‖≤D^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_joint
    ((isCompact_singleton (x:=(0:Space))).prod hA) N
  refine ⟨D,hD,?_⟩
  intro n hn hnN u w r₁ r₂ a z ha
  rw [jet_eq u w r₁ r₂ a z (by omega)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun p : Space×(Fin 3 → ℝ) => base p.2 p.1) (0,scaled a z)‖ :=
      PartialJetNorm.norm_slice_le contDiff_joint n 0 (scaled a z)
    _ ≤ D := hb n hnN (0,scaled a z) ⟨rfl,ha⟩
    _ ≤ D^n := by simpa only [pow_one] using pow_le_pow_right₀ hD hn

end DirichletWeylBound.GaussianTransverseIndependentChart
