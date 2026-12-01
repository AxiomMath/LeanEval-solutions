module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineSourceAction
open Matrix CongruenceSubgroup TernaryThetaAffineCoordinates TernaryThetaAffineIndex
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaAffineSourceDual

lemma residue_action_congr {N : ℕ} (g : Gamma0 N) (v w : Fin 3→ℤ)
    (h : residue (width N) (period N) v=residue (width N) (period N) w) :
    residue (width N) (period N) (action g v)=residue (width N) (period N) (action g w) := by
  obtain ⟨u,rfl⟩ := residue_eq_exists_shift (width N) (period N) v w h
  rw [action_add,action_scale,map_add,
    (residue_zero_iff (width N) (period N) _).mpr ⟨_,rfl⟩,add_zero]

/-- Descend actual original Gamma0 conjugation, using genuine integral residue representatives. -/
def act {N : ℕ} (g : Gamma0 N) (r : Residues (width N) (period N)) :
    Residues (width N) (period N) :=
  residue (width N) (period N) (action g (representative (width N) (period N) r))

lemma act_residue {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) :
    act g (residue (width N) (period N) v)=residue (width N) (period N) (action g v) :=
  residue_action_congr g _ _ (residue_representative _ _ _)

lemma act_one (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) : act (1:Gamma0 N) r=r := by
  rw [act,action_one,residue_representative]

lemma act_mul {N : ℕ} [NeZero N] (g h : Gamma0 N) (r : Residues (width N) (period N)) :
    act (g*h) r=act g (act h r) := by
  change residue (width N) (period N) (action (g*h) (representative (width N) (period N) r))=
    act g (residue (width N) (period N) (action h (representative (width N) (period N) r)))
  rw [act_residue,action_mul]

/-- Actual finite permutation representation of the original source subgroup. -/
def perm {N : ℕ} [NeZero N] (g : Gamma0 N) : Equiv.Perm (Residues (width N) (period N)) where
  toFun := act g
  invFun := act g⁻¹
  left_inv r := by rw [←act_mul,inv_mul_cancel,act_one]
  right_inv r := by rw [←act_mul,mul_inv_cancel,act_one]

lemma perm_apply {N : ℕ} [NeZero N] (g : Gamma0 N) (r : Residues (width N) (period N)) :
    perm g r=act g r := rfl

def representation (N : ℕ) [NeZero N] : Gamma0 N →* Equiv.Perm (Residues (width N) (period N)) where
  toFun := perm
  map_one' := by apply Equiv.ext;intro r;exact act_one N r
  map_mul' g h := by apply Equiv.ext;intro r;exact act_mul g h r

lemma affine_index_residue (N : ℕ) [NeZero N] :
    residueIndex N=residue (width N) (period N) ![4*(N:ℤ),0,0] := by
  have hn : 2*width N*1=4*N := by simp [width];omega
  change (((2*width N*(1:ZMod (width N)).val:ℕ):ZMod (2*(width N)^2)),0,0)=
    (((4*(N:ℤ):ℤ):ZMod (2*(width N)^2)),((0:ℤ):ZMod (period N)),((0:ℤ):ZMod (period N)))
  rw [one_val,hn]
  push_cast
  rfl

/-- The original affine coset is fixed by the actual source action on the full discriminant. -/
lemma affine_index_fixed {N : ℕ} [NeZero N] (g : Gamma0 N) :
    act g (residueIndex N)=residueIndex N := by
  rw [affine_index_residue,act_residue]
  have hd : g.val 0 0*g.val 1 1-g.val 0 1*g.val 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.val.property
  have hc := (TernaryThetaAffineSourceLattice.lower_mul g).symm
  have he : action g ![4*(N:ℤ),0,0]=![4*(N:ℤ),0,0]+
      scale (width N) (period N)
        ![g.val 0 1*TernaryThetaAffineSourceLattice.lower g,-g.val 0 0*g.val 0 1,
          TernaryThetaAffineSourceLattice.lower g*g.val 1 1] := by
    funext i
    fin_cases i <;> simp [action,scale,width,period]
    · rw [hc] at hd ⊢
      linear_combination 4*(N:ℤ)*hd
    · ring
    · ring
  rw [he,map_add,(residue_zero_iff (width N) (period N) _).mpr ⟨_,rfl⟩,add_zero]

end DirichletWeylBound.TernaryThetaAffineSourceAction
