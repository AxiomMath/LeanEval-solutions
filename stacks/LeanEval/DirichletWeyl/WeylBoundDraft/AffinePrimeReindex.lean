module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeInverseNumerator
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffinePrimeReindex
open PrimeHeckeRepresentatives AffinePrimeSupport PrimeInverseNumerator
variable (p : ℕ) [Fact p.Prime] {N : ℕ} (h : p.Coprime (2*N)) (r : ZMod (2*N))

/-- Actual enlarged integral-lattice image of an affine source vector. -/
def image (i : Index p) (v : Fiber N r) : Fiber N (residuePerm p h r) :=
  ⟨backward p v.val i,(supported_backward p h r v.val i).mpr v.property⟩

lemma image_injective (i : Index p) : Function.Injective (image p h r i) := by
  intro v w he
  exact Subtype.ext (backward_injective p i (congrArg Subtype.val he))

/-- Each source branch bijects exactly with its true p²-divisibility fiber. -/
def fiberEquiv (i : Index p) : Fiber N r ≃
    {u : Fiber N (residuePerm p h r) // PrimeSquareNeighborCount.Divisible p u.val i} := by
  apply Equiv.ofBijective (fun v=>⟨image p h r i v,
    (range_backward p _ i).mp ⟨v.val,rfl⟩⟩)
  constructor
  · intro v w he
    exact image_injective p h r i (congrArg Subtype.val he)
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩:=(range_backward p u.val i).mpr hu
    change backward p v i = u.val at hv
    have hs : Supported N r v := (supported_backward p h r v i).mp (by rw [hv];exact u.property)
    refine ⟨⟨v,hs⟩,?_⟩
    apply Subtype.ext
    exact Subtype.ext hv

lemma fiberEquiv_val (i : Index p) (v : Fiber N r) :
    (fiberEquiv p h r i v).val=image p h r i v := rfl

/-- Exact reindexing of one branch through the enlarged affine lattice. -/
lemma branch_tsum (i : Index p) (f : Fiber N (residuePerm p h r)→ℂ) :
    (∑'v : Fiber N r,f (image p h r i v))=
      ∑'u : Fiber N (residuePerm p h r),if PrimeSquareNeighborCount.Divisible p u.val i then f u else 0 := by
  classical
  calc
    _ = ∑'u : {u : Fiber N (residuePerm p h r) // PrimeSquareNeighborCount.Divisible p u.val i}, f u.val :=
      (fiberEquiv p h r i).tsum_eq (fun u=>f u.val)
    _ = _ := by
      convert (tsum_subtype {u : Fiber N (residuePerm p h r) | PrimeSquareNeighborCount.Divisible p u.val i} f) using 1
      all_goals
        apply tsum_congr
        intro u
        rfl

lemma finite_multiplicity (u : Fiber N (residuePerm p h r)) (c : ℂ) :
    (∑ i : Index p,if PrimeSquareNeighborCount.Divisible p u.val i then c else 0)=
      (PrimeSquareNeighborCount.count p u.val:ℂ)*c := by
  classical
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,PrimeSquareNeighborCount.count,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Literal finite source sum reindexed with the proved actual lattice multiplicities. -/
lemma sum_tsum (f : Fiber N (residuePerm p h r)→ℂ) (hf : Summable f) :
    (∑ i : Index p,∑'v : Fiber N r,f (image p h r i v))=
      ∑'u : Fiber N (residuePerm p h r),(PrimeSquareNeighborCount.count p u.val:ℂ)*f u := by
  classical
  simp_rw [branch_tsum]
  have hs (i : Index p) (_ : i∈Finset.univ) : Summable (fun u : Fiber N (residuePerm p h r)=>
      if PrimeSquareNeighborCount.Divisible p u.val i then f u else 0) :=
    hf.indicator {u | PrimeSquareNeighborCount.Divisible p u.val i}
  rw [←Summable.tsum_finsetSum hs]
  exact tsum_congr (fun u=>finite_multiplicity p h r u (f u))

end DirichletWeylBound.AffinePrimeReindex
