module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeOrbitUnfolding
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeActionConjugacy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeStabilizer
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance
open PrimeHeckeAction PrimeHeckeProjectiveAction PrimeHeckeOrbitUnfolding PrimeHeckeAdjointAlgebra
open CongruenceSubgroup HyperbolicQuotient
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime] {q : ℕ} (hpq : p.Coprime q)

lemma projection_mem (g : Gamma0 q) (i : Index p) :
    gamma0Projection q g ∈ stabilizer p i ↔ reindex p g.val i=i := by
  rw [stabilizer,MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have hh : (gamma0Projection q g)⁻¹ • i=i := inv_smul_eq_iff.mpr h.symm
    simpa only [← map_inv,projection_smul,Subgroup.coe_inv,inv_inv] using hh
  · intro h
    have hh : (gamma0Projection q g)⁻¹ • i=i := by
      simpa only [← map_inv,projection_smul,Subgroup.coe_inv,inv_inv] using h
    exact (inv_smul_eq_iff.mp hh).symm

lemma zero_fixed_of_upper (g : PrimeHeckeRepresentatives.SL2) (hB : (g 0 1 : ZMod p)=0) :
    reindex p g ((0 : ZMod p) : Index p)=((0 : ZMod p) : Index p) := by
  have hd : (g 0 0 : ZMod p)*(g 1 1 : ZMod p)-(g 0 1 : ZMod p)*(g 1 0 : ZMod p)=1 := by
    have he := congrArg (fun n : ℤ => (n : ZMod p)) g.property
    simpa only [Matrix.det_fin_two,Int.cast_sub,Int.cast_mul,Int.cast_one] using he
  have hA : (g 0 0 : ZMod p)≠0 := by
    intro hA
    simp [hA,hB] at hd
  rw [reindex_coe]
  simp [hB,hA]

lemma infty_fixed_of_lower (g : PrimeHeckeRepresentatives.SL2) (hC : (g 1 0 : ZMod p)=0) :
    reindex p g ∞=∞ := by rw [reindex_infty]; simp [hC]

lemma correction_infty_upper (g : Gamma0 q) (h : reindex p g.val ∞=∞) :
    ((gamma0 p hpq g ∞).val 0 1 : ZMod p)=0 := by
  have hf := PrimeHeckeReduction.gamma_factorization p g.val ∞
  rw [h] at hf
  have he := congrArg (fun M : PrimeHeckeRepresentatives.Mat2 => (M 0 1 : ZMod p)) hf
  simpa [matrix,Matrix.mul_apply,Fin.sum_univ_two,gamma0] using he

lemma correction_zero_lower (g : Gamma0 q)
    (h : reindex p g.val ((0 : ZMod p) : Index p)=((0 : ZMod p) : Index p)) :
    ((gamma0 p hpq g ((0 : ZMod p) : Index p)).val 1 0 : ZMod p)=0 := by
  have hf := PrimeHeckeReduction.gamma_factorization p g.val ((0 : ZMod p) : Index p)
  rw [h] at hf
  have he := congrArg (fun M : PrimeHeckeRepresentatives.Mat2 => (M 1 0 : ZMod p)) hf
  simpa [matrix,Matrix.mul_apply,Fin.sum_univ_two,gamma0] using he

include hpq in
/-- Every actual infinity-stabilizer element has its conjugate in the zero stabilizer. -/
lemma exists_forward (h : stabilizer p (q := q) ∞) :
    ∃ k : stabilizer p (q := q) ((0 : ZMod p) : Index p), ∀ z : UpperHalfPlane,
      real p ∞ • (h • z)=k • (real p ∞ • z) := by
  obtain ⟨g,hg⟩ := gamma0Projection_surjective q h.val
  have hgmem : gamma0Projection q g ∈ stabilizer p ∞ := hg.symm ▸ h.property
  have hfix := (projection_mem p g ∞).mp hgmem
  refine ⟨⟨gamma0Projection q (gamma0 p hpq g ∞),?_⟩,?_⟩
  · apply (projection_mem p _ _).mpr
    exact zero_fixed_of_upper p _ (correction_infty_upper p hpq g hfix)
  · intro z
    have he := point_factorization p hpq g ∞ z
    rw [hfix] at he
    change real p ∞ • (h.val • z)=gamma0Projection q (gamma0 p hpq g ∞) • (real p ∞ • z)
    rw [← hg]
    simpa only [gamma0Projection_smul] using! he

include hpq in
/-- The inverse rational branch gives the inverse subgroup correspondence. -/
lemma exists_backward (k : stabilizer p (q := q) ((0 : ZMod p) : Index p)) :
    ∃ h : stabilizer p (q := q) ∞, ∀ z : UpperHalfPlane,
      (real p ∞)⁻¹ • (k • z)=h • ((real p ∞)⁻¹ • z) := by
  obtain ⟨g,hg⟩ := gamma0Projection_surjective q k.val
  have hgmem : gamma0Projection q g ∈ stabilizer p ((0 : ZMod p) : Index p) := hg.symm ▸ k.property
  have hfix := (projection_mem p g _).mp hgmem
  refine ⟨⟨gamma0Projection q (gamma0 p hpq g ((0 : ZMod p) : Index p)),?_⟩,?_⟩
  · apply (projection_mem p _ _).mpr
    exact infty_fixed_of_lower p _ (correction_zero_lower p hpq g hfix)
  · intro z
    have he := point_factorization p hpq g ((0 : ZMod p) : Index p) z
    rw [hfix] at he
    change (real p ∞)⁻¹ • (k.val • z)=gamma0Projection q (gamma0 p hpq g ((0 : ZMod p) : Index p)) • ((real p ∞)⁻¹ • z)
    rw [← hg]
    simpa only [gamma0Projection_smul,inverse_infty] using! he

/-- Chosen from a proved actual matrix correspondence, with uniqueness supplied by faithful action. -/
def conjugate (h : stabilizer p (q := q) ∞) : stabilizer p (q := q) ((0 : ZMod p) : Index p) :=
  (exists_forward p hpq h).choose

lemma conjugate_smul (h : stabilizer p (q := q) ∞) (z : UpperHalfPlane) :
    real p ∞ • (h • z)=conjugate p hpq h • (real p ∞ • z) :=
  (exists_forward p hpq h).choose_spec z

lemma stabilizer_ext {i : Index p} {h k : stabilizer p (q := q) i}
    (he : ∀ z : UpperHalfPlane, h • z=k • z) : h=k := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  exact he

lemma conjugate_injective : Function.Injective (conjugate p hpq) :=
  HeckeActionConjugacy.injective (MulAction.toPerm (real p ∞)) (conjugate p hpq)
    (fun he => stabilizer_ext p he) (conjugate_smul p hpq)

lemma conjugate_surjective : Function.Surjective (conjugate p hpq) :=
  HeckeActionConjugacy.surjective (MulAction.toPerm (real p ∞)) (conjugate p hpq)
    (fun he => stabilizer_ext p he) (conjugate_smul p hpq) (exists_backward p hpq)

/-- The genuine subgroup equivalence implementing conjugation by diag(p,1) on the upper half-plane. -/
def conjugateEquiv : stabilizer p (q := q) ∞ ≃ stabilizer p (q := q) ((0 : ZMod p) : Index p) :=
  Equiv.ofBijective (conjugate p hpq) ⟨conjugate_injective p hpq,conjugate_surjective p hpq⟩

end DirichletWeylBound.PrimeHeckeStabilizer
