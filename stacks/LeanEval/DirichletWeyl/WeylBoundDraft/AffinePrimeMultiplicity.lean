module
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePrimeReindex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AffinePrimeMultiplicity
open AffinePrimeSupport PrimeHeckeRepresentatives PrimeNeighborReduction TernaryTraceZero
variable (p : ℕ) [Fact p.Prime] {N : ℕ} (h : p.Coprime (2*N))

/-- Genuine inverse-residue scaling map, with the target fiber written literally. -/
def scaleTo (r : ZMod (2*N)) (v : Fiber N ((residuePerm p h).symm r)) : Fiber N r :=
  ⟨(p:ℤ) • v.val,by simpa only [Equiv.apply_symm_apply] using
    (supported_scale p h ((residuePerm p h).symm r) v.val).mpr v.property⟩

omit [Fact p.Prime] in
lemma scaleTo_injective (r : ZMod (2*N)) : Function.Injective (scaleTo p h r) := by
  intro v w he
  apply Subtype.ext
  funext j
  exact mul_left_cancel₀ (scale_nonzero p h) (congrArg (fun u : Fiber N r=>u.val j) he)

lemma scaleTo_range (r : ZMod (2*N)) (u : Fiber N r) :
    u∈Set.range (scaleTo p h r) ↔ reduce p u.val=0 := by
  rw [ActualPrimeNeighborCount.reduce_zero_iff]
  constructor
  · rintro ⟨v,rfl⟩ j
    exact ⟨v.val j,rfl⟩
  · intro hu
    choose w hw using hu
    have he : u.val=(p:ℤ) • w := funext hw
    have hs : Supported N ((residuePerm p h).symm r) w := by
      apply (supported_scale p h ((residuePerm p h).symm r) w).mp
      simpa only [Equiv.apply_symm_apply,←he] using u.property
    exact ⟨⟨w,hs⟩,Subtype.ext he.symm⟩

/-- Literal middle quadratic character. -/
def character (v : Fin 3→ℤ) : ℂ := (quadraticChar (ZMod p) ((quadratic v:ℤ):ZMod p):ℤ)

lemma character_norm (v : Fin 3→ℤ) : ‖character p v‖≤1 := by
  by_cases hv : ((quadratic v:ℤ):ZMod p)=0
  · simp [character,hv]
  · rcases quadraticChar_dichotomy hv with he|he <;> simp [character,he]

lemma summable_character {ι : Type*} (v : ι→(Fin 3→ℤ)) (f : ι→ℂ) (hf : Summable f) :
    Summable (fun i=>character p (v i)*f i) := by
  apply Summable.of_norm
  apply hf.norm.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro i
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (character_norm p _)

lemma count_scale_formula (hp2 : p≠2) (v : Fin 3→ℤ) :
    (PrimeSquareNeighborCount.count p ((p:ℤ) • v):ℂ)=
      1+character p v+(if reduce p v=0 then (p:ℂ) else 0) := by
  classical
  rw [PrimeSquareNeighborCount.count_scale]
  by_cases hv : reduce p v=0
  · have hQ : ((quadratic v:ℤ):ZMod p)=0 := by
      rw [←ActualPrimeNeighborCount.reduce_quadratic,hv]
      simp [quadratic]
    simp [hv,TraceZeroInvariantCount.count_zero,ZMod.card,character,hQ,add_comm]
  · have hc:=TraceZeroInvariantCount.count_nonzero (by simpa only [ZMod.ringChar_zmod_n] using hp2) (reduce p v) hv
    rw [ActualPrimeNeighborCount.reduce_quadratic] at hc
    have hc' : (TraceZeroInvariantCount.count (reduce p v):ℂ)=1+character p v := by
      unfold character
      exact_mod_cast hc
    simp only [hc',ite_eq_right hv,add_zero]

omit [Fact p.Prime] in
lemma square_scale (v : Fin 3→ℤ) : (p:ℤ)^2∣quadratic ((p:ℤ) • v) := by
  refine ⟨quadratic v,?_⟩
  simp only [quadratic,Pi.smul_apply,smul_eq_mul]
  ring

lemma summable_count (r : ZMod (2*N)) (f : Fiber N (residuePerm p h r)→ℂ) (hf : Summable f) :
    Summable (fun u=>(PrimeSquareNeighborCount.count p u.val:ℂ)*f u) := by
  classical
  have hs (i : Index p) (_ : i∈Finset.univ) : Summable (fun u : Fiber N (residuePerm p h r)=>
      if PrimeSquareNeighborCount.Divisible p u.val i then f u else 0) :=
    hf.indicator {u | PrimeSquareNeighborCount.Divisible p u.val i}
  exact (summable_sum hs).congr (fun u=>AffinePrimeReindex.finite_multiplicity p h r u (f u))

def filtered (r : ZMod (2*N)) (f : Fiber N (residuePerm p h r)→ℂ)
    (u : Fiber N (residuePerm p h r)) : ℂ := if (p:ℤ)^2∣quadratic u.val then f u else 0

def correction (r : ZMod (2*N)) (f : Fiber N (residuePerm p h r)→ℂ)
    (u : Fiber N (residuePerm p h r)) : ℂ := (PrimeSquareNeighborCount.count p u.val:ℂ)*f u-filtered p h r f u

lemma correction_support (hp2 : p≠2) (r : ZMod (2*N)) (f : Fiber N (residuePerm p h r)→ℂ) :
    Function.support (correction p h r f) ⊆ Set.range (scale p h (r:=r)) := by
  classical
  intro u hu
  by_contra hr
  have hv : reduce p u.val≠0 := by
    simpa only [scale_range,←ActualPrimeNeighborCount.reduce_zero_iff] using hr
  apply hu
  dsimp [correction,filtered]
  rw [PrimeSquareNeighborCount.primitive_count p hp2 u.val hv]
  split_ifs <;> simp

lemma correction_scale (hp2 : p≠2) (r : ZMod (2*N)) (f : Fiber N (residuePerm p h r)→ℂ)
    (w : Fiber N r) : correction p h r f (scale p h w)=
      character p w.val*f (scale p h w)+(if reduce p w.val=0 then (p:ℂ)*f (scale p h w) else 0) := by
  classical
  dsimp [correction,filtered]
  rw [show (scale p h w).val=(p:ℤ) • w.val from rfl,count_scale_formula p hp2,
    ite_eq_left (square_scale p w.val)]
  split_ifs <;> ring

/-- Complete actual enlarged-lattice multiplicity formula, including both moved residues. -/
lemma sum_formula (hp2 : p≠2) (r : ZMod (2*N))
    (f : Fiber N (residuePerm p h r)→ℂ) (hf : Summable f) :
    (∑ i : Index p,∑'v : Fiber N r,f (AffinePrimeReindex.image p h r i v))=
      (∑'u : Fiber N (residuePerm p h r),if (p:ℤ)^2∣quadratic u.val then f u else 0)+
      (∑'w : Fiber N r,character p w.val*f (scale (N:=N) p h (r:=r) w))+
      (p:ℂ)*(∑'v : Fiber N ((residuePerm p h).symm r),f (scale (N:=N) p h (r:=r) (scaleTo p h r v))) := by
  classical
  let a := filtered p h r f
  let d := correction p h r f
  have ha : Summable a := by
    apply Summable.of_norm
    apply hf.norm.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro u
    dsimp [a,filtered]
    split_ifs <;> simp
  have hd : Summable d := (summable_count p h r f hf).sub ha
  have hds := correction_support p h hp2 r f
  have hdv := correction_scale p h hp2 r f
  have hfs : Summable (fun w : Fiber N r=>f (scale (N:=N) p h (r:=r) w)) := hf.comp_injective (i:=scale (N:=N) p h (r:=r)) (scale_injective p h r)
  have hchar:=summable_character p (fun w : Fiber N r=>w.val) _ hfs
  have hz : Summable (fun w : Fiber N r=>if reduce p w.val=0 then (p:ℂ)*f (scale (N:=N) p h (r:=r) w) else 0) := by
    apply Summable.of_norm
    apply (hfs.mul_left (p:ℂ)).norm.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro w
    split_ifs <;> simp
    positivity
  have hzs : Function.support (fun w : Fiber N r=>if reduce p w.val=0 then (p:ℂ)*f (scale (N:=N) p h (r:=r) w) else 0) ⊆
      Set.range (scaleTo p h r) := by
    intro w hw
    apply (scaleTo_range p h r w).mpr
    by_contra he
    exact hw (by simp [he])
  rw [AffinePrimeReindex.sum_tsum p h r f hf]
  calc
    _ = (∑'u,a u)+(∑'u,d u) := by
      rw [←ha.tsum_add hd]
      apply tsum_congr
      intro u
      dsimp [d,correction]
      ring
    _ = (∑'u,a u)+(∑'w : Fiber N r,d (scale (N:=N) p h (r:=r) w)) := by
      rw [(scale_injective p h r).tsum_eq hds]
    _ = (∑'u,a u)+(∑'w : Fiber N r,character p w.val*f (scale (N:=N) p h (r:=r) w))+
        (∑'w : Fiber N r,if reduce p w.val=0 then (p:ℂ)*f (scale (N:=N) p h (r:=r) w) else 0) := by
      dsimp only [d]
      simp_rw [hdv]
      rw [hchar.tsum_add hz,add_assoc]
    _ = _ := by
      rw [←(scaleTo_injective p h r).tsum_eq hzs]
      have hv (v : Fiber N ((residuePerm p h).symm r)) : reduce p (scaleTo p h r v).val=0 :=
        (scaleTo_range p h r _).mp ⟨v,rfl⟩
      simp_rw [hv,ite_true]
      rw [tsum_mul_left]
      rfl

end DirichletWeylBound.AffinePrimeMultiplicity
