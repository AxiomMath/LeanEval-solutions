module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddCosets
open UpperHalfPlane TernaryThetaLattice TernaryThetaOddFinite TernaryThetaOddSchwartz
open TernaryThetaEuclidean TernaryGaussianLattice

/-- Literal decomposition of the original integral lattice by the auxiliary diagonal residue. -/
def coordinate (N : ℕ) (r : ZMod 3) (w : Fin 3 → ℤ) : Lattice N :=
  ⟨![(r.val:ℤ)+3*w 0,w 1,(N:ℤ)*w 2],⟨w 2,rfl⟩⟩

lemma coordinate_residue (N : ℕ) (r : ZMod 3) (w : Fin 3 → ℤ) :
    ((coordinate N r w).val 0:ZMod 3)=r := by
  have h3 : (3:ZMod 3)=0 := by decide
  simp [coordinate,h3]

lemma coordinate_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (fun p : ZMod 3 × (Fin 3 → ℤ) => coordinate N p.1 p.2) := by
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  constructor
  · rintro ⟨r,v⟩ ⟨s,w⟩ h
    have hrs : r=s := by simpa only [coordinate_residue] using congrArg (fun v : Lattice N => (v.val 0:ZMod 3)) h
    subst s
    congr 1
    have h0 := congrArg (fun v : Lattice N => v.val 0) h
    have h1 := congrArg (fun v : Lattice N => v.val 1) h
    have h2 := congrArg (fun v : Lattice N => v.val 2) h
    simp only [coordinate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
    funext i
    fin_cases i
    · change v 0=w 0
      change (r.val:ℤ)+3*v 0=(r.val:ℤ)+3*w 0 at h0
      omega
    · exact h1
    · exact mul_left_cancel₀ hN h2
  · intro v
    obtain ⟨c,hc⟩ := v.property
    refine ⟨((v.val 0:ZMod 3),![v.val 0/3,v.val 1,c]),?_⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · change (((v.val 0:ZMod 3).val:ℤ)+3*(v.val 0/3))=v.val 0
      rw [ZMod.val_intCast]
      omega
    · rfl
    · simpa [coordinate] using hc.symm

def coordinateEquiv (N : ℕ) [NeZero N] : (ZMod 3 × (Fin 3 → ℤ)) ≃ Lattice N :=
  Equiv.ofBijective (fun p => coordinate N p.1 p.2) (coordinate_bijective N)

lemma coordinateEquiv_apply (N : ℕ) [NeZero N] (r : ZMod 3) (w : Fin 3 → ℤ) :
    coordinateEquiv N (r,w)=coordinate N r w := rfl

def offset (r : ZMod 3) : Space := vector ![(r.val:ℝ),0,0]

lemma coordinate_real (N : ℕ) (r : ZMod 3) (w : Fin 3 → ℤ) :
    vector (real (coordinate N r w).val)=offset r+vector ![3*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)] := by
  ext i
  fin_cases i <;> simp [coordinate,offset,real,vector]

def coset (N : ℕ) (r : ZMod 3) (z τ : ℍ) : ℂ :=
  ∑'w : Fin 3 → ℤ,euclideanTest z τ (offset r+vector ![3*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)])

/-- Exact, absolutely convergent finite-coset presentation of the concrete eta-weighted theta. -/
lemma raw_cosets (N : ℕ) [NeZero N] (z τ : ℍ) :
    raw N z τ=∑r : ZMod 3,(sign r:ℂ)*coset N r z τ := by
  have hs := (coordinateEquiv N).summable_iff.mpr (summable_term N z τ)
  simp only [Function.comp_def] at hs
  unfold raw
  rw [←(coordinateEquiv N).tsum_eq]
  rw [hs.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [coordinateEquiv_apply,term,coordinate_residue]
  rw [tsum_mul_left]
  congr 1
  apply tsum_congr
  intro w
  rw [←euclideanTest_vector,coordinate_real]

end DirichletWeylBound.TernaryThetaOddCosets
