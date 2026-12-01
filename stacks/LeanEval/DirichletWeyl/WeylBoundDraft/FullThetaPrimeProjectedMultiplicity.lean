module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeMultiplicity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeProjectedMultiplicity
open OnePoint PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant TernaryThetaAffineSourceSpace
open FullThetaPrimeDual FullThetaPrimeBranch FullThetaPrimeScalar FullThetaPrimeResidue FullThetaPrimeFiber
open FullThetaPrimeMultiplicity
variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2*N))

lemma project_count (hp2 : p≠2) (r : Residues (width N) (period N))
    (f : (Fin 3→ℤ)→ℂ) (hf : ∀s,Summable (fun v : Fiber N s=>f v.val)) :
    project N (sum N (fun v=>(PrimeSquareNeighborCount.count p (clear N v):ℂ)*f v)) r=
      project N (sum N (filtered p N f)) r+
      project N (sum N (fun v=>character p N v*f ((p:ℤ) • v))) ((scalar p N h).symm r)+
      (p:ℂ)*project N (sum N (fun v=>f ((p:ℤ) • ((p:ℤ) • v)))) ((scalar p N h).symm ((scalar p N h).symm r)) := by
  have he : sum N (fun v=>(PrimeSquareNeighborCount.count p (clear N v):ℂ)*f v)=
      (sum N (filtered p N f)+(fun s=>sum N (fun v=>character p N v*f ((p:ℤ) • v)) ((scalar p N h).symm s)))+
      (p:ℂ) • (fun s=>sum N (fun v=>f ((p:ℤ) • ((p:ℤ) • v))) ((scalar p N h).symm ((scalar p N h).symm s))) := by
    funext s
    exact sum_formula p N h hp2 s f (hf s)
  rw [he,map_add,map_add,_root_.map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [scalar_symm_project]
  rw [scalar_symm_project p N h (fun s=>sum N (fun v=>f ((p:ℤ) • ((p:ℤ) • v))) ((scalar p N h).symm s))]
  rw [scalar_symm_project]

/-- Projected full-dual neighbor identity with exact low, middle, and high residue transports. -/
lemma sum_formula (hp2 : p≠2) (r : Residues (width N) (period N))
    (f : (Fin 3→ℤ)→ℂ) (hf : ∀s,Summable (fun v : Fiber N s=>f v.val)) :
    (∑ i : Index p,project N (sum N (fun v=>f (backward p N v i))) r)=
      project N (sum N (filtered p N f)) (scalar p N h (delta p N h r))+
      project N (sum N (fun v=>character p N v*f ((p:ℤ) • v))) (delta p N h r)+
      (p:ℂ)*project N (sum N (fun v=>f ((p:ℤ) • ((p:ℤ) • v)))) ((scalar p N h).symm (delta p N h r)) := by
  rw [FullThetaPrimeReindex.projected_sum p N h r f hf,project_count p N h hp2 _ f hf,
    beta_infty p N h,Equiv.symm_apply_apply]

end DirichletWeylBound.FullThetaPrimeProjectedMultiplicity
