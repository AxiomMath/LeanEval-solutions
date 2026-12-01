module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveFourCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.HActualMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveFourReindex
open HOctantPoisson GlobalHSeries

/-- The fourth H coordinate is exactly the original complementary modulus. -/
def equivalence : (ℕ+×PositiveFrequency)≃Index where
  toFun p := ((p.2 0,p.2 1),(p.2 2,p.1))
  invFun v := (v.2.2,HActualMellin.frequency v)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  right_inv v := rfl

lemma frequency_equivalence (n : PositiveFrequency)(r : ℕ+) :
    HActualMellin.frequency ((n 0,n 1),(n 2,r))=n := by
  funext i
  fin_cases i <;> rfl

lemma tsum_reindex (f : Index→ℂ)(hf : Summable f) :
    (∑'v,f v)=∑'r : ℕ+,∑'n : PositiveFrequency,f ((n 0,n 1),(n 2,r)) := by
  rw [←equivalence.tsum_eq f]
  have hs := equivalence.summable_iff.mpr hf
  exact hs.tsum_prod' hs.prod_factor

/-- Exact finite positive-integer initial, including the empty N=0 case. -/
def initial (N : ℕ) : Finset ℕ+ := (Finset.range N).image Nat.succPNat

lemma mem_initial (N : ℕ)(k : ℕ+) : k∈initial N ↔ k.val≤N := by
  classical
  change k ∈ (Finset.range N).image Nat.succPNat ↔ _
  rw [Finset.mem_image]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨j,hj,hk⟩
    have he := congrArg PNat.val hk
    change j+1=k.val at he
    omega
  · intro hk
    refine ⟨k.natPred,?_,PNat.succPNat_natPred k⟩
    change k.val-1<N
    have hk0 : 0<k.val := k.property
    omega

def box (N : Fin 4→ℕ) : Finset Index :=
  ((initial (N 0)).product (initial (N 1))).product ((initial (N 2)).product (initial (N 3)))

lemma mem_box (N : Fin 4→ℕ)(v : Index) : v∈box N ↔ ∀i,(PositiveFourCutoff.coordinates v i).val≤N i := by
  classical
  constructor
  · intro hv i
    have hp := Finset.mem_product.mp hv
    have h01 := Finset.mem_product.mp hp.1
    have h23 := Finset.mem_product.mp hp.2
    fin_cases i
    · exact (mem_initial _ _).mp h01.1
    · exact (mem_initial _ _).mp h01.2
    · exact (mem_initial _ _).mp h23.1
    · exact (mem_initial _ _).mp h23.2
  · intro h
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_product.mpr ⟨(mem_initial _ _).mpr (h 0),(mem_initial _ _).mpr (h 1)⟩
    · exact Finset.mem_product.mpr ⟨(mem_initial _ _).mpr (h 2),(mem_initial _ _).mpr (h 3)⟩

lemma cutoff_sample (N : Fin 4→ℕ)(v : Index) :
    PositiveFourCutoff.value N (HSeriesMellin.point v)=if v∈box N then 1 else 0 := by
  simp only [PositiveFourCutoff.sample,mem_box]

/-- The smooth cutoff restricts the actual lattice sum exactly, with no boundary error. -/
lemma tsum_cutoff (N : Fin 4→ℕ)(f : Index→ℂ) :
    (∑'v,(PositiveFourCutoff.value N (HSeriesMellin.point v):ℂ)*f v)=∑v∈box N,f v := by
  classical
  simp_rw [cutoff_sample]
  rw [tsum_eq_sum (s:=box N) (fun v hv=>by simp [hv])]
  apply Finset.sum_congr rfl
  intro v hv
  simp [hv]

end DirichletWeylBound.PositiveFourReindex
