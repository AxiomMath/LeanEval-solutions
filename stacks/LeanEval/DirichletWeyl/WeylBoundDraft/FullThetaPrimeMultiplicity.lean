module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeReindex
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeMultiplicity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeMultiplicity
open PrimeHeckeRepresentatives PrimeNeighborReduction TernaryTraceZero
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open FullThetaPrimeDual FullThetaPrimeScalar FullThetaPrimeFiber
variable (p N : ℕ) [Fact p.Prime] (h : p.Coprime (2*N))

/-- Literal quadratic character of the denominator-cleared physical norm. -/
def character (v : Fin 3→ℤ) : ℂ := AffinePrimeMultiplicity.character p (clear N v)

def filtered (f : (Fin 3→ℤ)→ℂ) (v : Fin 3→ℤ) : ℂ :=
  if (p:ℤ)^2∣quadratic (clear N v) then f v else 0

def correction (f : (Fin 3→ℤ)→ℂ) (v : Fin 3→ℤ) : ℂ :=
  (PrimeSquareNeighborCount.count p (clear N v):ℂ)*f v-filtered p N f v

lemma summable_count (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ)
    (hf : Summable (fun v : Fiber N r=>f v.val)) :
    Summable (fun v : Fiber N r=>(PrimeSquareNeighborCount.count p (clear N v.val):ℂ)*f v.val) := by
  classical
  have hs (i : Index p) (_ : i∈Finset.univ) : Summable (fun v : Fiber N r=>
      if PrimeSquareNeighborCount.Divisible p (clear N v.val) i then f v.val else 0) :=
    hf.indicator {v | PrimeSquareNeighborCount.Divisible p (clear N v.val) i}
  exact (summable_sum hs).congr (fun v=>FullThetaPrimeReindex.finite_multiplicity p N v.val (f v.val))

lemma correction_support (hp2 : p≠2) (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ) :
    Function.support (fun v : Fiber N r=>correction p N f v.val)⊆Set.range (scaleTo p N h r) := by
  classical
  intro v hv
  by_contra hr
  have hz : reduce p (clear N v.val)≠0 := by
    intro he
    exact hr ((scaleTo_range p N h r v).mpr ((reduce_clear_zero_iff p N h v.val).mp he))
  apply hv
  dsimp [correction,filtered]
  rw [PrimeSquareNeighborCount.primitive_count p hp2 _ hz]
  split_ifs <;> simp

include h in
lemma correction_scale (hp2 : p≠2) (f : (Fin 3→ℤ)→ℂ) (v : Fin 3→ℤ) :
    correction p N f ((p:ℤ) • v)=character p N v*f ((p:ℤ) • v)+
      (if reduce p v=0 then (p:ℂ)*f ((p:ℤ) • v) else 0) := by
  classical
  dsimp [correction,filtered,character]
  rw [clear_smul,AffinePrimeMultiplicity.count_scale_formula p hp2,
    ite_eq_left (AffinePrimeMultiplicity.square_scale p (clear N v))]
  simp only [reduce_clear_zero_iff p N h]
  split_ifs <;> ring

lemma summable_scaled (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ)
    (hf : Summable (fun v : Fiber N r=>f v.val)) :
    Summable (fun v : Fiber N ((scalar p N h).symm r)=>f (scaleTo p N h r v).val) :=
  hf.comp_injective (i:=scaleTo p N h r) (scaleTo_injective p N h r)

lemma summable_middle (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ)
    (hf : Summable (fun v : Fiber N r=>f v.val)) :
    Summable (fun v : Fiber N ((scalar p N h).symm r)=>character p N v.val*f (scaleTo p N h r v).val) := by
  exact AffinePrimeMultiplicity.summable_character p
    (fun v : Fiber N ((scalar p N h).symm r)=>clear N v.val)
    (fun v=>f (scaleTo p N h r v).val) (summable_scaled p N h r f hf)

lemma summable_zero (r : Residues (width N) (period N)) (f : (Fin 3→ℤ)→ℂ)
    (hf : Summable (fun v : Fiber N r=>f v.val)) :
    Summable (fun v : Fiber N ((scalar p N h).symm r)=>
      if reduce p v.val=0 then (p:ℂ)*f (scaleTo p N h r v).val else 0) := by
  apply Summable.of_norm
  apply ((summable_scaled p N h r f hf).mul_left (p:ℂ)).norm.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro v
  split_ifs <;> simp
  positivity

/-- Exact full-discriminant multiplicity, with all three residue arguments retained. -/
lemma sum_formula (hp2 : p≠2) (r : Residues (width N) (period N))
    (f : (Fin 3→ℤ)→ℂ) (hf : Summable (fun v : Fiber N r=>f v.val)) :
    sum N (fun v=>(PrimeSquareNeighborCount.count p (clear N v):ℂ)*f v) r=
      sum N (filtered p N f) r+
      sum N (fun v=>character p N v*f ((p:ℤ) • v)) ((scalar p N h).symm r)+
      (p:ℂ)*sum N (fun v=>f ((p:ℤ) • ((p:ℤ) • v))) ((scalar p N h).symm ((scalar p N h).symm r)) := by
  classical
  let a : Fiber N r→ℂ := fun v=>filtered p N f v.val
  let d : Fiber N r→ℂ := fun v=>correction p N f v.val
  have ha : Summable a := by
    apply Summable.of_norm
    apply hf.norm.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro v
    dsimp [a,filtered]
    split_ifs <;> simp
  have hd : Summable d := (summable_count p N r f hf).sub ha
  have hds := correction_support p N h hp2 r f
  have hchar := summable_middle p N h r f hf
  have hz := summable_zero p N h r f hf
  have hzs : Function.support (fun v : Fiber N ((scalar p N h).symm r)=>
      if reduce p v.val=0 then (p:ℂ)*f (scaleTo p N h r v).val else 0)⊆
      Set.range (scaleTo p N h ((scalar p N h).symm r)) := by
    intro v hv
    apply (scaleTo_range p N h _ v).mpr
    by_contra he
    exact hv (by simp [he])
  change (∑'v : Fiber N r,(PrimeSquareNeighborCount.count p (clear N v.val):ℂ)*f v.val)=_
  calc
    _ = (∑'v,a v)+(∑'v,d v) := by
      rw [←ha.tsum_add hd]
      apply tsum_congr
      intro v
      dsimp [a,d,correction]
      ring
    _ = (∑'v,a v)+(∑'w : Fiber N ((scalar p N h).symm r),d (scaleTo p N h r w)) := by
      rw [(scaleTo_injective p N h r).tsum_eq hds]
    _ = (∑'v,a v)+(∑'w : Fiber N ((scalar p N h).symm r),character p N w.val*f (scaleTo p N h r w).val)+
        (∑'w : Fiber N ((scalar p N h).symm r),if reduce p w.val=0 then (p:ℂ)*f (scaleTo p N h r w).val else 0) := by
      have hc (w : Fiber N ((scalar p N h).symm r)) : d (scaleTo p N h r w)=
          character p N w.val*f (scaleTo p N h r w).val+
            (if reduce p w.val=0 then (p:ℂ)*f (scaleTo p N h r w).val else 0) :=
        correction_scale p N h hp2 f w.val
      simp_rw [hc]
      rw [hchar.tsum_add hz,add_assoc]
    _ = _ := by
      rw [←(scaleTo_injective p N h ((scalar p N h).symm r)).tsum_eq hzs]
      have hv (v : Fiber N ((scalar p N h).symm ((scalar p N h).symm r))) :
          reduce p (scaleTo p N h ((scalar p N h).symm r) v).val=0 :=
        (scaleTo_range p N h _ _).mp ⟨v,rfl⟩
      simp_rw [hv,ite_true]
      rw [tsum_mul_left]
      rfl

end DirichletWeylBound.FullThetaPrimeMultiplicity
