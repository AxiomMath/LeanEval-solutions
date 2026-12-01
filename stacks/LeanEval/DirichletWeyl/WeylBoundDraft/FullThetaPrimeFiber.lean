module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeFiber
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic
open FullThetaPrimeScalar

/-- The literal fiber of the actual rectangular discriminant map. -/
abbrev Fiber (N : ℕ) (r : Residues (width N) (period N)) :=
  {v : Fin 3→ℤ // residue (width N) (period N) v=r}

lemma scale_injective (N : ℕ) [NeZero N] :
    Function.Injective (scale (width N) (period N)) := by
  intro v w h
  have hw : (width N:ℤ)≠0 := by simp [width,NeZero.ne N]
  have hp : (period N:ℤ)≠0 := by simp [period,NeZero.ne N]
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)) (congrFun h 0)
  · exact mul_left_cancel₀ hp (congrFun h 1)
  · exact mul_left_cancel₀ hp (congrFun h 2)

/-- Integer lattice parametrization of every full component, with its actual representative. -/
def point (N : ℕ) (r : Residues (width N) (period N)) (w : Fin 3→ℤ) : Fiber N r :=
  ⟨representative (width N) (period N) r+scale (width N) (period N) w,by
    rw [map_add,residue_representative,(residue_zero_iff _ _ _).mpr ⟨w,rfl⟩,add_zero]⟩

lemma point_injective (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) :
    Function.Injective (point N r) := by
  intro v w h
  exact scale_injective N (add_left_cancel (congrArg Subtype.val h))

lemma point_surjective (N : ℕ) (r : Residues (width N) (period N)) :
    Function.Surjective (point N r) := by
  intro v
  obtain ⟨w,hw⟩:=residue_eq_exists_shift (width N) (period N) v.val
    (representative (width N) (period N) r) (v.property.trans (residue_representative _ _ _).symm)
  exact ⟨w,Subtype.ext hw.symm⟩

def equivalence (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) :
    (Fin 3→ℤ) ≃ Fiber N r := Equiv.ofBijective (point N r) ⟨point_injective N r,point_surjective N r⟩

lemma equivalence_apply (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (w : Fin 3→ℤ) :
    equivalence N r w=point N r w := rfl

/-- A component sum, retaining the honest infinite lattice fiber. -/
def sum (N : ℕ) (f : (Fin 3→ℤ)→ℂ) (r : Residues (width N) (period N)) : ℂ :=
  ∑'v : Fiber N r,f v.val

lemma sum_point (N : ℕ) [NeZero N] (f : (Fin 3→ℤ)→ℂ) (r : Residues (width N) (period N)) :
    sum N f r=∑'w : Fin 3→ℤ,f (point N r w).val :=
  ((equivalence N r).tsum_eq (fun v=>f v.val)).symm

variable (p N : ℕ) (h : p.Coprime (2*N))

/-- Scalar multiplication between the true full residue fibers. -/
def scaleTo (r : Residues (width N) (period N)) (v : Fiber N ((scalar p N h).symm r)) : Fiber N r :=
  ⟨(p:ℤ) • v.val,by rw [←scalar_residue p N h,v.property,Equiv.apply_symm_apply]⟩

lemma scaleTo_injective [Fact p.Prime] (r : Residues (width N) (period N)) :
    Function.Injective (scaleTo p N h r) := by
  intro v w hv
  apply Subtype.ext
  ext i
  exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (congrArg (fun u : Fiber N r=>u.val i) hv)

lemma scaleTo_range [Fact p.Prime] (r : Residues (width N) (period N)) (v : Fiber N r) :
    v∈Set.range (scaleTo p N h r) ↔ PrimeNeighborReduction.reduce p v.val=0 := by
  rw [ActualPrimeNeighborCount.reduce_zero_iff]
  constructor
  · rintro ⟨w,rfl⟩ i
    exact ⟨w.val i,rfl⟩
  · intro hv
    choose w hw using hv
    have he : v.val=(p:ℤ) • w := funext hw
    have hr : residue (width N) (period N) w=(scalar p N h).symm r := by
      apply (scalar p N h).injective
      rw [scalar_residue,←he,v.property,Equiv.apply_symm_apply]
    exact ⟨⟨w,hr⟩,Subtype.ext he.symm⟩

end DirichletWeylBound.FullThetaPrimeFiber
