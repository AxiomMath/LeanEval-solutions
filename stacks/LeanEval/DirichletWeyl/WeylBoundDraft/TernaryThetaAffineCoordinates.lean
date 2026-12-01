module
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineSplitSelector

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineCoordinates
open Matrix TernaryThetaLattice

/-- First conductor period of the literal affine support. -/
def width (N : ℕ) : ℕ := 2*N
/-- Second rectangular parameter before the half-source dilation. -/
def period (N : ℕ) : ℕ := 4*N

instance width_neZero (N : ℕ) [NeZero N] : NeZero (width N) :=
  ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
instance period_neZero (N : ℕ) [NeZero N] : NeZero (period N) :=
  ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩

abbrev Selected (N : ℕ) := {v : Lattice N // AffineSplitSelector.selected N v.val}

/-- Exact affine coordinates in the SAME original level-N lattice. -/
def coordinate (N : ℕ) (w : Fin 3→ℤ) : Selected N := by
  refine ⟨⟨![1+(width N:ℤ)*w 0,2*w 1,(width N:ℤ)*w 2],⟨2*w 2,?_⟩⟩,?_⟩
  · simp [width]
    ring
  · refine ⟨⟨w 1,rfl⟩,⟨w 2,?_⟩,⟨w 0,?_⟩⟩ <;> simp [width]

lemma coordinate_val (N : ℕ) (w : Fin 3→ℤ) :
    (coordinate N w).val.val=![1+(width N:ℤ)*w 0,2*w 1,(width N:ℤ)*w 2] := rfl

lemma coordinate_bijective (N : ℕ) [NeZero N] : Function.Bijective (coordinate N) := by
  have hN : (width N:ℤ)≠0 := by exact_mod_cast NeZero.ne (width N)
  constructor
  · intro v w h
    have h0 := congrArg (fun s : Selected N=>s.val.val 0) h
    have h1 := congrArg (fun s : Selected N=>s.val.val 1) h
    have h2 := congrArg (fun s : Selected N=>s.val.val 2) h
    change 1+(width N:ℤ)*v 0=1+(width N:ℤ)*w 0 at h0
    change 2*v 1=2*w 1 at h1
    change (width N:ℤ)*v 2=(width N:ℤ)*w 2 at h2
    funext i
    fin_cases i
    · exact mul_left_cancel₀ hN (add_left_cancel h0)
    · exact mul_left_cancel₀ (by norm_num : (2:ℤ)≠0) h1
    · exact mul_left_cancel₀ hN h2
  · intro v
    obtain ⟨b,hb⟩ := v.property.1
    obtain ⟨c,hc⟩ := v.property.2.1
    obtain ⟨a,ha⟩ := v.property.2.2
    refine ⟨![a,b,c],?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · change 1+(width N:ℤ)*a=v.val.val 0
      simp only [width,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [ha]
    · exact hb.symm
    · change (width N:ℤ)*c=v.val.val 2
      simpa only [width,Nat.cast_mul,Nat.cast_ofNat] using hc.symm

/-- Every affine supported vector occurs once, with no density or orbit assumption. -/
def coordinateEquiv (N : ℕ) [NeZero N] : (Fin 3→ℤ) ≃ Selected N :=
  Equiv.ofBijective (coordinate N) (coordinate_bijective N)

lemma coordinateEquiv_val (N : ℕ) [NeZero N] (w : Fin 3→ℤ) :
    (coordinateEquiv N w).val.val=![1+(width N:ℤ)*w 0,2*w 1,(width N:ℤ)*w 2] := rfl

end DirichletWeylBound.TernaryThetaAffineCoordinates
