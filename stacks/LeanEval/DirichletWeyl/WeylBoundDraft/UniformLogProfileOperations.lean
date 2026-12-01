module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseDensityJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.UniformLogProfileOperations
open ProductMellin

/-- Multiplication by a fixed smooth function preserves a uniform compact logarithmic family. -/
def multiply {P : Type*} (F : UniformLogProfileFamily P) (h : Space 4 → ℂ)
    (hh : ContDiff ℝ ∞ h) : UniformLogProfileFamily P where
  value p z := F.value p z*h z
  supportSet := F.supportSet
  compact := F.compact
  smooth p := (F.smooth p).mul hh
  support p := tsupport_mul_subset_left.trans (F.support p)
  jets N := by
    obtain ⟨D,hD,hb⟩ := F.jets N
    obtain ⟨E,hE,he⟩ := CompactJetBounds.exists_jet_bound hh F.compact N
    refine ⟨2^N*D*E,by
      have hp : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
      calc
        1=1*1*1 := by norm_num
        _≤2^N*D*E := by gcongr,?_⟩
    intro p j hj z hz
    apply (norm_iteratedFDeriv_mul_le (F.smooth p) hh z (n := j) (by simp)).trans
    have hs : (∑i∈Finset.range (j+1),(j.choose i:ℝ))=2^j := by exact_mod_cast Nat.sum_range_choose j
    calc
      _ ≤ ∑i∈Finset.range (j+1),(j.choose i:ℝ)*D*E := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i≤N := by have := Finset.mem_range.mp hi;omega
        gcongr
        · exact hb p i hi' z hz
        · exact he (j-i) (by omega) z hz
      _ = 2^j*D*E := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hs]
      _ ≤ _ := by gcongr;norm_num

/-- Exact fixed logarithmic Mellin multiplier, including the reciprocal modulus square. -/
def multiplier (ρ : Fin 4 → ℝ) (z : Space 4) : ℂ :=
  (Real.exp (-∑i,ρ i*z i):ℂ)*(Real.exp (2*z 3):ℂ)

lemma smooth_multiplier (ρ : Fin 4 → ℝ) : ContDiff ℝ ∞ (multiplier ρ) := by
  apply ContDiff.mul
  · apply Complex.ofRealCLM.contDiff.comp
    exact (ContDiff.sum (fun i _=>contDiff_const.mul (contDiff_coordinate i))).neg.exp
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_coordinate 3)).exp)

def mellinWeight {P : Type*} (F : UniformLogProfileFamily P) (ρ : Fin 4 → ℝ) : UniformLogProfileFamily P :=
  multiply F (multiplier ρ) (smooth_multiplier ρ)

lemma mellinWeight_value {P : Type*} (F : UniformLogProfileFamily P) (ρ : Fin 4 → ℝ) (p : P) :
    (mellinWeight F ρ).value p=AdmissibleShortTransverseDensityJets.weight (F.value p) ρ := by
  funext z
  simp only [mellinWeight,multiply,multiplier,AdmissibleShortTransverseDensityJets.weight,
    CompactLogMellin.weighted,Complex.real_smul]
  ring
end DirichletWeylBound.UniformLogProfileOperations
