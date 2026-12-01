module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeFiber
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeNormalizer
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeReindex
open OnePoint PrimeHeckeRepresentatives FullThetaPrimeDual FullThetaPrimeBranch
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceSpace FullThetaPrimeResidue FullThetaPrimeFiber
variable (p N : ℕ) [Fact p.Prime] (h : p.Coprime (2*N))

/-- The image lies in its actual branch residue, which depends on the branch. -/
def image (r : Residues (width N) (period N)) (i : Index p) (v : Fiber N r) : Fiber N (beta p N i r) :=
  ⟨backward p N v.val i,by rw [←beta_residue,v.property]⟩

lemma image_injective (r : Residues (width N) (period N)) (i : Index p) :
    Function.Injective (image p N r i) := by
  intro v w hv
  exact Subtype.ext (backward_injective p N i (congrArg Subtype.val hv))

def fiberEquiv (r : Residues (width N) (period N)) (i : Index p) :
    Fiber N r ≃ {v : Fiber N (beta p N i r) // PrimeSquareNeighborCount.Divisible p (clear N v.val) i} := by
  apply Equiv.ofBijective (fun v=>⟨image p N r i v,(range_backward p N h _ i).mp ⟨v.val,rfl⟩⟩)
  constructor
  · intro v w hv
    exact image_injective p N r i (congrArg Subtype.val hv)
  · rintro ⟨v,hv⟩
    obtain ⟨w,hw⟩ := (range_backward p N h v.val i).mpr hv
    change backward p N w i=v.val at hw
    have hr : residue (width N) (period N) w=r := by
      apply beta_injective p N h i
      rw [beta_residue,hw,v.property]
    refine ⟨⟨w,hr⟩,?_⟩
    exact Subtype.ext (Subtype.ext hw)

include h in
lemma branch_tsum (r : Residues (width N) (period N)) (i : Index p) (f : (Fin 3→ℤ)→ℂ) :
    (∑'v : Fiber N r,f (backward p N v.val i))=
      ∑'v : Fiber N (beta p N i r),if PrimeSquareNeighborCount.Divisible p (clear N v.val) i then f v.val else 0 := by
  classical
  calc
    _ = ∑'v : {v : Fiber N (beta p N i r) // PrimeSquareNeighborCount.Divisible p (clear N v.val) i},f v.val.val :=
      (fiberEquiv p N h r i).tsum_eq (fun v=>f v.val.val)
    _ = _ := by
      convert (tsum_subtype {v : Fiber N (beta p N i r) | PrimeSquareNeighborCount.Divisible p (clear N v.val) i}
        (fun v=>f v.val)) using 1
      all_goals apply tsum_congr; intro v; rfl

lemma finite_multiplicity (v : Fin 3→ℤ) (c : ℂ) :
    (∑ i : Index p,if PrimeSquareNeighborCount.Divisible p (clear N v) i then c else 0)=
      (PrimeSquareNeighborCount.count p (clear N v):ℂ)*c := by
  classical
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,PrimeSquareNeighborCount.count,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma sum_filtered (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ)
    (hf : Summable (fun v : Fiber N r=>f v.val)) :
    (∑ i : Index p,sum N (fun v=>if PrimeSquareNeighborCount.Divisible p (clear N v) i then f v else 0) r)=
      sum N (fun v=>(PrimeSquareNeighborCount.count p (clear N v):ℂ)*f v) r := by
  classical
  have hs (i : Index p) (_ : i∈Finset.univ) : Summable (fun v : Fiber N r=>
      if PrimeSquareNeighborCount.Divisible p (clear N v.val) i then f v.val else 0) :=
    hf.indicator {v | PrimeSquareNeighborCount.Divisible p (clear N v.val) i}
  unfold sum
  rw [←Summable.tsum_finsetSum hs]
  exact tsum_congr (fun v=>finite_multiplicity p N v.val (f v.val))

include h in
/-- Full source projection makes the branch residues agree before summing multiplicities. -/
lemma projected_sum [NeZero N] (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ)
    (hf : ∀s,Summable (fun v : Fiber N s=>f v.val)) :
    (∑ i : Index p,project N (sum N (fun v=>f (backward p N v i))) r)=
      project N (sum N (fun v=>(PrimeSquareNeighborCount.count p (clear N v):ℂ)*f v)) (beta p N ∞ r) := by
  classical
  have hb (i : Index p) : sum N (fun v=>f (backward p N v i))=
      fun s=>sum N (fun v=>if PrimeSquareNeighborCount.Divisible p (clear N v) i then f v else 0) (beta p N i s) := by
    funext s
    exact branch_tsum p N h s i f
  simp_rw [hb,FullThetaPrimeNormalizer.project_beta p N h]
  rw [←Finset.sum_apply,←map_sum]
  apply congrArg (fun U=>project N U (beta p N ∞ r))
  funext s
  simp only [Finset.sum_apply]
  exact sum_filtered p N s f (hf s)

end DirichletWeylBound.FullThetaPrimeReindex
