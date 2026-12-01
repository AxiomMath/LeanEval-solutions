module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileOperations

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.UniformLogProfileCompactMultiplier
open ProductMellin

/-- A jointly smooth multiplier with parameters in one compact set preserves the
uniform jet bounds. The constant precedes every original and multiplier index. -/
def multiply {P : Type*} (F : UniformLogProfileFamily P)
    (h : (Fin 4 → ℝ)×Space 4 → ℂ) (hh : ContDiff ℝ ∞ h)
    (S : Set (Fin 4 → ℝ)) (hS : IsCompact S) : UniformLogProfileFamily (P×S) where
  value p z := F.value p.1 z*h (p.2,z)
  supportSet := F.supportSet
  compact := F.compact
  smooth p := (F.smooth p.1).mul (hh.comp (contDiff_const.prodMk contDiff_id))
  support p := tsupport_mul_subset_left.trans (F.support p.1)
  jets N := by
    obtain ⟨D,hD,hb⟩ := F.jets N
    obtain ⟨E,hE,he⟩ := CompactJetBounds.exists_jet_bound hh (hS.prod F.compact) N
    refine ⟨2^N*D*E,by
      have hp : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
      calc
        1=1*1*1 := by norm_num
        _≤2^N*D*E := by gcongr,?_⟩
    intro p j hj z hz
    have hs : ContDiff ℝ ∞ (fun z : Space 4 => h (p.2,z)) := hh.comp (contDiff_const.prodMk contDiff_id)
    apply (norm_iteratedFDeriv_mul_le (F.smooth p.1) hs z (n:=j) (by simp)).trans
    have hsum : (∑i∈Finset.range (j+1),(j.choose i:ℝ))=2^j := by exact_mod_cast Nat.sum_range_choose j
    calc
      _ ≤ ∑i∈Finset.range (j+1),(j.choose i:ℝ)*D*E := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i≤N := by have := Finset.mem_range.mp hi;omega
        gcongr
        · exact hb p.1 i hi' z hz
        · exact (PartialJetNorm.norm_slice_snd_le hh (j-i) p.2 z).trans
            (he (j-i) (by omega) (p.2,z) ⟨p.2.2,hz⟩)
      _ = 2^j*D*E := by simp_rw [mul_assoc];rw [←Finset.sum_mul,hsum]
      _ ≤ _ := by gcongr;norm_num

/-- Pure real Mellin reweighting; the original density already supplies its modulus square. -/
def exponential (p : (Fin 4 → ℝ)×Space 4) : ℂ :=
  (Real.exp (-∑i,p.1 i*p.2 i):ℂ)

lemma smooth_exponential : ContDiff ℝ ∞ exponential := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.exp
  apply ContDiff.neg
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).mul ((contDiff_coordinate i).comp contDiff_snd)

def realWeight {P : Type*} (F : UniformLogProfileFamily P)
    (S : Set (Fin 4 → ℝ)) (hS : IsCompact S) : UniformLogProfileFamily (P×S) :=
  multiply F exponential smooth_exponential S hS

lemma realWeight_value {P : Type*} (F : UniformLogProfileFamily P)
    (S : Set (Fin 4 → ℝ)) (hS : IsCompact S) (p : P) (ρ : S) (z : Space 4) :
    (realWeight F S hS).value (p,ρ) z=CompactLogMellin.weighted (F.value p) ρ z := by
  simp only [realWeight,multiply,exponential,CompactLogMellin.weighted,Complex.real_smul]
  ring

lemma realWeight_tsupport {P : Type*} (F : UniformLogProfileFamily P)
    (S : Set (Fin 4 → ℝ)) (hS : IsCompact S) (p : P) (ρ : S) :
    tsupport ((realWeight F S hS).value (p,ρ))=tsupport (F.value p) := by
  apply congrArg closure
  ext z
  change F.value p z*(Real.exp (-∑i,(ρ:Fin 4 → ℝ) i*z i):ℂ)≠0 ↔ F.value p z≠0
  have he : (Real.exp (-∑i,(ρ:Fin 4 → ℝ) i*z i):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  constructor
  · intro h hf
    exact h (by rw [hf,zero_mul])
  · intro hf
    exact mul_ne_zero hf he

end DirichletWeylBound.UniformLogProfileCompactMultiplier
