module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedCosets
open UpperHalfPlane TernaryThetaLattice TernaryThetaOddFinite TernaryThetaOddSchwartz
open TernaryThetaEuclidean TernaryGaussianLattice
variable {q : ℕ} [NeZero q]

/-- Exact diagonal-residue subdivision; no change to the original lattice. -/
def coordinate (N : ℕ) (r : ZMod q) (w : Fin 3→ℤ) : Lattice N :=
  ⟨![(r.val:ℤ)+(q:ℤ)*w 0,w 1,(N:ℤ)*w 2],⟨w 2,rfl⟩⟩

lemma coordinate_residue (N : ℕ) (r : ZMod q) (w : Fin 3→ℤ) :
    ((coordinate N r w).val 0:ZMod q)=r := by simp [coordinate]

lemma coordinate_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (fun p : ZMod q × (Fin 3→ℤ)=>coordinate N p.1 p.2) := by
  have hN : (N:ℤ)≠0 := by exact_mod_cast NeZero.ne N
  have hq : (q:ℤ)≠0 := by exact_mod_cast NeZero.ne q
  constructor
  · rintro ⟨r,v⟩ ⟨s,w⟩ h
    have hrs : r=s := by simpa only [coordinate_residue] using congrArg (fun v : Lattice N=>(v.val 0:ZMod q)) h
    subst s
    congr 1
    have h0 := congrArg (fun v : Lattice N=>v.val 0) h
    have h1 := congrArg (fun v : Lattice N=>v.val 1) h
    have h2 := congrArg (fun v : Lattice N=>v.val 2) h
    simp only [coordinate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
    funext i
    fin_cases i
    · exact mul_left_cancel₀ hq (add_left_cancel h0)
    · exact h1
    · exact mul_left_cancel₀ hN h2
  · intro v
    obtain ⟨c,hc⟩ := v.property
    refine ⟨((v.val 0:ZMod q),![v.val 0/q,v.val 1,c]),?_⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · change (((v.val 0:ZMod q).val:ℤ)+(q:ℤ)*(v.val 0/q))=v.val 0
      rw [ZMod.val_intCast]
      exact Int.emod_add_mul_ediv (v.val 0) q
    · rfl
    · simpa [coordinate] using hc.symm

def coordinateEquiv (N : ℕ) [NeZero N] : (ZMod q × (Fin 3→ℤ)) ≃ Lattice N :=
  Equiv.ofBijective (fun p=>coordinate N p.1 p.2) (coordinate_bijective N)

lemma coordinateEquiv_apply (N : ℕ) [NeZero N] (r : ZMod q) (w : Fin 3→ℤ) :
    coordinateEquiv N (r,w)=coordinate N r w := rfl

def offset (r : ZMod q) : Space := vector ![(r.val:ℝ),0,0]

lemma coordinate_real (N : ℕ) (r : ZMod q) (w : Fin 3→ℤ) :
    vector (real (coordinate N r w).val)=offset r+vector ![(q:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)] := by
  ext i
  fin_cases i <;> simp [coordinate,offset,real,vector]

def coset (N : ℕ) (r : ZMod q) (z τ : ℍ) : ℂ :=
  ∑'w : Fin 3→ℤ,euclideanTest z τ (offset r+vector ![(q:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)])

/-- The literal original χ-weighted source kernel is a finite sum over the true diagonal residues. -/
lemma raw_cosets (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.raw χ z τ=∑r : ZMod q,χ r*coset (q*q) r z τ := by
  have hs := (coordinateEquiv (q:=q) (q*q)).summable_iff.mpr
    (TernaryThetaRamifiedOddFinite.summable_term χ z τ)
  simp only [Function.comp_def] at hs
  unfold TernaryThetaRamifiedOddFinite.raw
  rw [←(coordinateEquiv (q:=q) (q*q)).tsum_eq]
  rw [hs.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [coordinateEquiv_apply,TernaryThetaRamifiedOddFinite.term,
    TernaryThetaRamifiedOddFinite.finite,coordinate_residue]
  rw [tsum_mul_left]
  congr 1
  apply tsum_congr
  intro w
  rw [←euclideanTest_vector,coordinate_real]

end DirichletWeylBound.TernaryThetaRamifiedCosets
